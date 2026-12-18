import Section6Pilot.TradeIndexPairs
namespace Section6Pilot.Direct39585
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 1, 0, 1, 0, 2, 1], [0, 1, 0, 1, 0, 2, 2], [0, 1, 0, 1, 0, 2, 3], [0, 1, 0, 1, 2, 2, 1], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 1], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 0, 2, 1], [0, 1, 0, 2, 0, 2, 2], [0, 1, 0, 2, 0, 2, 3], [0, 1, 0, 2, 0, 3, 1], [0, 1, 0, 2, 0, 3, 2], [0, 1, 0, 2, 0, 3, 3], [0, 1, 0, 2, 0, 3, 4], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 0, 2, 0, 1], [0, 1, 1, 0, 2, 0, 2], [0, 1, 1, 0, 2, 0, 3], [0, 1, 1, 0, 2, 2, 1], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 1], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 0, 0, 1], [0, 1, 1, 2, 0, 0, 2], [0, 1, 1, 2, 0, 0, 3], [0, 1, 1, 2, 0, 2, 1], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 1], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 0, 1], [0, 1, 1, 2, 3, 0, 2], [0, 1, 1, 2, 3, 0, 3], [0, 1, 1, 2, 3, 0, 4], [0, 1, 1, 2, 3, 2, 1], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 1], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 1], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 2, 0, 1], [0, 1, 2, 0, 2, 0, 2], [0, 1, 2, 0, 2, 0, 3], [0, 1, 2, 0, 2, 3, 1], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 0, 1], [0, 1, 2, 0, 3, 0, 2], [0, 1, 2, 0, 3, 0, 3], [0, 1, 2, 0, 3, 0, 4], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 0, 1], [0, 1, 2, 1, 0, 0, 2], [0, 1, 2, 1, 0, 0, 3], [0, 1, 2, 1, 0, 3, 1], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 2, 0, 1], [0, 1, 2, 1, 2, 0, 2], [0, 1, 2, 1, 2, 0, 3], [0, 1, 2, 1, 2, 3, 1], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 0, 1], [0, 1, 2, 1, 3, 0, 2], [0, 1, 2, 1, 3, 0, 3], [0, 1, 2, 1, 3, 0, 4], [0, 1, 2, 1, 3, 3, 1], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 1], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 2, 0, 1], [0, 1, 2, 3, 2, 0, 2], [0, 1, 2, 3, 2, 0, 3], [0, 1, 2, 3, 2, 0, 4], [0, 1, 2, 3, 2, 3, 1], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 1], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row42744 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 16 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 15 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row42744
theorem row42775 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 162 → ¬ val e A B aux 176 → ¬ val e A B aux 163 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 15 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row42775
theorem row42806 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 106 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 105 (face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row42806
theorem row42837 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 164 → ¬ val e A B aux 266 → ¬ val e A B aux 167 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 105 (face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row42837
theorem row42938 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 32 → ¬ val e A B aux 77 → ¬ val e A B aux 33 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 31 (face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 76 (face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 32 (face (rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row42938
theorem row42969 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 192 → ¬ val e A B aux 237 → ¬ val e A B aux 193 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 31 (face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 76 (face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 32 (face (rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row42969
theorem row43000 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 34 → ¬ val e A B aux 59 → ¬ val e A B aux 37 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 33 (face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 58 (face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 36 (face (rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43000
theorem row43031 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 194 → ¬ val e A B aux 219 → ¬ val e A B aux 197 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 33 (face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 58 (face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 36 (face (rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43031
theorem row43070 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 42 → ¬ val e A B aux 117 → ¬ val e A B aux 43 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 41 (face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 116 (face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 42 (face (rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43070
theorem row43101 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 202 → ¬ val e A B aux 277 → ¬ val e A B aux 203 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 41 (face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 116 (face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 42 (face (rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43101
theorem row43132 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 44 → ¬ val e A B aux 55 → ¬ val e A B aux 47 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 43 (face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 54 (face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 46 (face (rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43132
theorem row43163 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 204 → ¬ val e A B aux 215 → ¬ val e A B aux 207 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 43 (face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 54 (face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 46 (face (rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43163
theorem row43194 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 45 → ¬ val e A B aux 121 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 120 (face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 44 (face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row43194
theorem row43196 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 205 → ¬ val e A B aux 281 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 120 (face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 44 (face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row43196
theorem row43229 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 228 → ¬ val e A B aux 230 → ¬ val e A B aux 235 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,6,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 67 (face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 69 (face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 74 (face (rev ⟨1,6,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43229
theorem row43260 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 89 → ¬ val e A B aux 116 → ¬ val e A B aux 90 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 88 (face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 115 (face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 89 (face (rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43260
theorem row43291 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 249 → ¬ val e A B aux 276 → ¬ val e A B aux 250 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 88 (face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 115 (face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 89 (face (rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43291
theorem row43322 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 95 → ¬ val e A B aux 98 → ¬ val e A B aux 102 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,5,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 94 (face ⟨0,5,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 97 (face ⟨0,5,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 101 (face (rev ⟨0,5,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43322
theorem row43353 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 255 → ¬ val e A B aux 258 → ¬ val e A B aux 262 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,5,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 94 (face ⟨0,5,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 97 (face ⟨0,5,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 101 (face (rev ⟨0,5,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43353
theorem row43384 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 96 → ¬ val e A B aux 129 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 128 (face ⟨1,3,0,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 95 (face ⟨1,3,0,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row43384
theorem row43386 (h : Context G e A B 39585) (aux : Nat → Prop) :
    val e A B aux 256 → ¬ val e A B aux 289 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 128 (face ⟨1,3,0,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 95 (face ⟨1,3,0,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row43386
end Section6Pilot.Direct39585
namespace Section6Pilot.Direct39587
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 1, 1, 0, 2, 0, 1], [0, 1, 1, 0, 2, 0, 2], [0, 1, 1, 0, 2, 0, 3], [0, 1, 1, 0, 2, 2, 1], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 1], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 0, 0, 1], [0, 1, 1, 2, 0, 0, 2], [0, 1, 1, 2, 0, 0, 3], [0, 1, 1, 2, 0, 2, 1], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 1], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 0, 1], [0, 1, 1, 2, 3, 0, 2], [0, 1, 1, 2, 3, 0, 3], [0, 1, 1, 2, 3, 0, 4], [0, 1, 1, 2, 3, 2, 1], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 1], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 1], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 2, 0, 1], [0, 1, 2, 0, 2, 0, 2], [0, 1, 2, 0, 2, 0, 3], [0, 1, 2, 0, 2, 3, 1], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 0, 1], [0, 1, 2, 0, 3, 0, 2], [0, 1, 2, 0, 3, 0, 3], [0, 1, 2, 0, 3, 0, 4], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 0, 1], [0, 1, 2, 1, 0, 0, 2], [0, 1, 2, 1, 0, 0, 3], [0, 1, 2, 1, 0, 3, 1], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 2, 0, 1], [0, 1, 2, 1, 2, 0, 2], [0, 1, 2, 1, 2, 0, 3], [0, 1, 2, 1, 2, 3, 1], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 0, 1], [0, 1, 2, 1, 3, 0, 2], [0, 1, 2, 1, 3, 0, 3], [0, 1, 2, 1, 3, 0, 4], [0, 1, 2, 1, 3, 3, 1], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 1], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 2, 0, 1], [0, 1, 2, 3, 2, 0, 2], [0, 1, 2, 3, 2, 0, 3], [0, 1, 2, 3, 2, 0, 4], [0, 1, 2, 3, 2, 3, 1], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 1], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row35706 (h : Context G e A B 39587) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 47 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 46 (face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35706
theorem row35737 (h : Context G e A B 39587) (aux : Nat → Prop) :
    val e A B aux 132 → ¬ val e A B aux 177 → ¬ val e A B aux 133 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 46 (face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35737
theorem row35768 (h : Context G e A B 39587) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 29 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 28 (face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35768
theorem row35799 (h : Context G e A B 39587) (aux : Nat → Prop) :
    val e A B aux 134 → ¬ val e A B aux 159 → ¬ val e A B aux 137 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 28 (face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35799
theorem row35838 (h : Context G e A B 39587) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 87 → ¬ val e A B aux 13 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 86 (face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 12 (face (rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35838
theorem row35869 (h : Context G e A B 39587) (aux : Nat → Prop) :
    val e A B aux 142 → ¬ val e A B aux 217 → ¬ val e A B aux 143 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 86 (face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 12 (face (rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35869
theorem row35900 (h : Context G e A B 39587) (aux : Nat → Prop) :
    val e A B aux 14 → ¬ val e A B aux 25 → ¬ val e A B aux 17 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 24 (face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 16 (face (rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35900
theorem row35931 (h : Context G e A B 39587) (aux : Nat → Prop) :
    val e A B aux 144 → ¬ val e A B aux 155 → ¬ val e A B aux 147 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 24 (face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 16 (face (rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35931
theorem row35970 (h : Context G e A B 39587) (aux : Nat → Prop) :
    val e A B aux 38 → ¬ val e A B aux 40 → ¬ val e A B aux 45 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,6,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 37 (face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 39 (face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 44 (face (rev ⟨1,6,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35970
theorem row36001 (h : Context G e A B 39587) (aux : Nat → Prop) :
    val e A B aux 168 → ¬ val e A B aux 170 → ¬ val e A B aux 175 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,6,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 37 (face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 39 (face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 44 (face (rev ⟨1,6,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36001
theorem row36032 (h : Context G e A B 39587) (aux : Nat → Prop) :
    val e A B aux 59 → ¬ val e A B aux 86 → ¬ val e A B aux 60 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 58 (face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 85 (face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 59 (face (rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36032
theorem row36063 (h : Context G e A B 39587) (aux : Nat → Prop) :
    val e A B aux 189 → ¬ val e A B aux 216 → ¬ val e A B aux 190 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 58 (face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 85 (face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 59 (face (rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36063
theorem row36094 (h : Context G e A B 39587) (aux : Nat → Prop) :
    val e A B aux 65 → ¬ val e A B aux 72 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 71 (face ⟨2,4,0,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,4,0,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 64 (face ⟨2,4,0,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row36094
theorem row36096 (h : Context G e A B 39587) (aux : Nat → Prop) :
    val e A B aux 195 → ¬ val e A B aux 202 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 71 (face ⟨2,4,0,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,4,0,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 64 (face ⟨2,4,0,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row36096
theorem row36098 (h : Context G e A B 39587) (aux : Nat → Prop) :
    val e A B aux 66 → ¬ val e A B aux 99 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 98 (face ⟨1,3,0,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 65 (face ⟨1,3,0,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row36098
theorem row36100 (h : Context G e A B 39587) (aux : Nat → Prop) :
    val e A B aux 196 → ¬ val e A B aux 229 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 98 (face ⟨1,3,0,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 65 (face ⟨1,3,0,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row36100
end Section6Pilot.Direct39587
namespace Section6Pilot.Direct39588
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 0, 1, 2, 2], [0, 0, 1, 0, 1, 2, 3], [0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 0, 2, 1], [0, 1, 0, 1, 0, 2, 2], [0, 1, 0, 1, 0, 2, 3], [0, 1, 0, 1, 2, 2, 1], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 1], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 0, 2, 1], [0, 1, 0, 2, 0, 2, 2], [0, 1, 0, 2, 0, 2, 3], [0, 1, 0, 2, 0, 3, 1], [0, 1, 0, 2, 0, 3, 2], [0, 1, 0, 2, 0, 3, 3], [0, 1, 0, 2, 0, 3, 4], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 0, 2, 0, 1], [0, 1, 2, 0, 2, 0, 2], [0, 1, 2, 0, 2, 0, 3], [0, 1, 2, 0, 2, 3, 1], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 0, 1], [0, 1, 2, 0, 3, 0, 2], [0, 1, 2, 0, 3, 0, 3], [0, 1, 2, 0, 3, 0, 4], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 0, 1], [0, 1, 2, 1, 0, 0, 2], [0, 1, 2, 1, 0, 0, 3], [0, 1, 2, 1, 0, 3, 1], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 2, 0, 1], [0, 1, 2, 1, 2, 0, 2], [0, 1, 2, 1, 2, 0, 3], [0, 1, 2, 1, 2, 3, 1], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 0, 1], [0, 1, 2, 1, 3, 0, 2], [0, 1, 2, 1, 3, 0, 3], [0, 1, 2, 1, 3, 0, 4], [0, 1, 2, 1, 3, 3, 1], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 1], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 2, 0, 1], [0, 1, 2, 3, 2, 0, 2], [0, 1, 2, 3, 2, 0, 3], [0, 1, 2, 3, 2, 0, 4], [0, 1, 2, 3, 2, 3, 1], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 1], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row35425 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 9 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,4,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 8 (face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35425
theorem row35456 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 155 → ¬ val e A B aux 162 → ¬ val e A B aux 156 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,4,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 8 (face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35456
theorem row35487 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35487
theorem row35518 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 157 → ¬ val e A B aux 159 → ¬ val e A B aux 160 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35518
theorem row35549 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 11 → ¬ val e A B aux 126 → ¬ val e A B aux 14 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,1,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 10 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 125 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face (rev ⟨0,1,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35549
theorem row35580 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 164 → ¬ val e A B aux 279 → ¬ val e A B aux 167 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 10 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 125 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face (rev ⟨0,1,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35580
theorem row35611 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 127 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 126 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row35611
theorem row35613 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 165 → ¬ val e A B aux 280 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 126 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row35613
theorem row35614 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 165 → ¬ val e A B aux 280 → ¬ val e A B aux 172 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,1,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 126 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 18 (face (rev ⟨0,1,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35614
theorem row35615 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 32 → ¬ val e A B aux 46 → ¬ val e A B aux 33 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 31 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 45 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 32 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35615
theorem row35646 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 185 → ¬ val e A B aux 199 → ¬ val e A B aux 186 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 31 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 45 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 32 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35646
theorem row35677 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 34 → ¬ val e A B aux 99 → ¬ val e A B aux 37 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 33 (face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 98 (face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 36 (face (rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35677
theorem row35708 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 187 → ¬ val e A B aux 252 → ¬ val e A B aux 190 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 33 (face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 98 (face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 36 (face (rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35708
theorem row35739 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 35 → ¬ val e A B aux 101 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 100 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 34 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row35739
theorem row35741 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 188 → ¬ val e A B aux 254 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 100 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 34 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row35741
theorem row35743 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 41 → ¬ val e A B aux 43 → ¬ val e A B aux 44 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,6,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 40 (face ⟨1,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 42 (face ⟨1,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 43 (face (rev ⟨1,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35743
theorem row35774 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 194 → ¬ val e A B aux 196 → ¬ val e A B aux 197 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,6,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 40 (face ⟨1,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 42 (face ⟨1,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 43 (face (rev ⟨1,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35774
theorem row35805 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 61 → ¬ val e A B aux 63 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 62 (face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,6,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 60 (face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row35805
theorem row35807 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 214 → ¬ val e A B aux 216 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 62 (face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,6,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 60 (face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row35807
theorem row35809 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 82 → ¬ val e A B aux 83 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 82 (face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 81 (face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row35809
theorem row35811 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 235 → ¬ val e A B aux 236 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 82 (face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 81 (face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row35811
theorem row35813 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 88 → ¬ val e A B aux 91 → ¬ val e A B aux 95 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,5,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 87 (face ⟨0,5,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 90 (face ⟨0,5,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 94 (face (rev ⟨0,5,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35813
theorem row35844 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 241 → ¬ val e A B aux 244 → ¬ val e A B aux 248 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,5,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 87 (face ⟨0,5,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 90 (face ⟨0,5,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 94 (face (rev ⟨0,5,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35844
theorem row35875 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 89 → ¬ val e A B aux 92 → ¬ val e A B aux 122 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,5,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 88 (face ⟨0,5,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 91 (face ⟨0,5,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 121 (face (rev ⟨0,5,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35875
theorem row35906 (h : Context G e A B 39588) (aux : Nat → Prop) :
    val e A B aux 242 → ¬ val e A B aux 245 → ¬ val e A B aux 275 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,5,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 88 (face ⟨0,5,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 91 (face ⟨0,5,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 121 (face (rev ⟨0,5,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35906
end Section6Pilot.Direct39588
namespace Section6Pilot.Direct39589
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 1, 0, 1, 0, 2, 1], [0, 1, 0, 1, 0, 2, 2], [0, 1, 0, 1, 0, 2, 3], [0, 1, 0, 1, 2, 2, 1], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 1], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 0, 2, 1], [0, 1, 0, 2, 0, 2, 2], [0, 1, 0, 2, 0, 2, 3], [0, 1, 0, 2, 0, 3, 1], [0, 1, 0, 2, 0, 3, 2], [0, 1, 0, 2, 0, 3, 3], [0, 1, 0, 2, 0, 3, 4], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 0, 2, 0, 1], [0, 1, 2, 0, 2, 0, 2], [0, 1, 2, 0, 2, 0, 3], [0, 1, 2, 0, 2, 3, 1], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 0, 1], [0, 1, 2, 0, 3, 0, 2], [0, 1, 2, 0, 3, 0, 3], [0, 1, 2, 0, 3, 0, 4], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 0, 1], [0, 1, 2, 1, 0, 0, 2], [0, 1, 2, 1, 0, 0, 3], [0, 1, 2, 1, 0, 3, 1], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 2, 0, 1], [0, 1, 2, 1, 2, 0, 2], [0, 1, 2, 1, 2, 0, 3], [0, 1, 2, 1, 2, 3, 1], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 0, 1], [0, 1, 2, 1, 3, 0, 2], [0, 1, 2, 1, 3, 0, 3], [0, 1, 2, 1, 3, 0, 4], [0, 1, 2, 1, 3, 3, 1], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 1], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 2, 0, 1], [0, 1, 2, 3, 2, 0, 2], [0, 1, 2, 3, 2, 0, 3], [0, 1, 2, 3, 2, 0, 4], [0, 1, 2, 3, 2, 3, 1], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 1], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row30095 (h : Context G e A B 39589) (aux : Nat → Prop) :
    val e A B aux 31 → ¬ val e A B aux 33 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 32 (face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,6,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 30 (face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30095
theorem row30165 (h : Context G e A B 39589) (aux : Nat → Prop) :
    val e A B aux 59 → ¬ val e A B aux 92 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 91 (face ⟨1,3,0,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 58 (face ⟨1,3,0,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30165
theorem row30167 (h : Context G e A B 39589) (aux : Nat → Prop) :
    val e A B aux 182 → ¬ val e A B aux 215 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 91 (face ⟨1,3,0,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 58 (face ⟨1,3,0,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30167
end Section6Pilot.Direct39589
namespace Section6Pilot.Direct39596
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 0, 2, 1], [0, 1, 0, 1, 0, 2, 2], [0, 1, 0, 1, 0, 2, 3], [0, 1, 0, 1, 2, 2, 1], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 1], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 0, 2, 1], [0, 1, 0, 2, 0, 2, 2], [0, 1, 0, 2, 0, 2, 3], [0, 1, 0, 2, 0, 3, 1], [0, 1, 0, 2, 0, 3, 2], [0, 1, 0, 2, 0, 3, 3], [0, 1, 0, 2, 0, 3, 4], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 1, 0, 0, 1], [0, 1, 2, 1, 0, 0, 2], [0, 1, 2, 1, 0, 0, 3], [0, 1, 2, 1, 0, 3, 1], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 2, 0, 1], [0, 1, 2, 1, 2, 0, 2], [0, 1, 2, 1, 2, 0, 3], [0, 1, 2, 1, 2, 3, 1], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 0, 1], [0, 1, 2, 1, 3, 0, 2], [0, 1, 2, 1, 3, 0, 3], [0, 1, 2, 1, 3, 0, 4], [0, 1, 2, 1, 3, 3, 1], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 1], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 2, 0, 1], [0, 1, 2, 3, 2, 0, 2], [0, 1, 2, 3, 2, 0, 3], [0, 1, 2, 3, 2, 0, 4], [0, 1, 2, 3, 2, 3, 1], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 1], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row30885 (h : Context G e A B 39596) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 97 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 96 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30885
theorem row30887 (h : Context G e A B 39596) (aux : Nat → Prop) :
    val e A B aux 125 → ¬ val e A B aux 220 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 96 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30887
theorem row30889 (h : Context G e A B 39596) (aux : Nat → Prop) :
    val e A B aux 22 → ¬ val e A B aux 36 → ¬ val e A B aux 23 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 21 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 35 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 22 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30889
theorem row30920 (h : Context G e A B 39596) (aux : Nat → Prop) :
    val e A B aux 145 → ¬ val e A B aux 159 → ¬ val e A B aux 146 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 21 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 35 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 22 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30920
theorem row30951 (h : Context G e A B 39596) (aux : Nat → Prop) :
    val e A B aux 24 → ¬ val e A B aux 69 → ¬ val e A B aux 27 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 23 (face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 68 (face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 26 (face (rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30951
theorem row30982 (h : Context G e A B 39596) (aux : Nat → Prop) :
    val e A B aux 147 → ¬ val e A B aux 192 → ¬ val e A B aux 150 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 23 (face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 68 (face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 26 (face (rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30982
theorem row31021 (h : Context G e A B 39596) (aux : Nat → Prop) :
    val e A B aux 31 → ¬ val e A B aux 33 → ¬ val e A B aux 34 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,6,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 30 (face ⟨1,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 32 (face ⟨1,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 33 (face (rev ⟨1,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31021
theorem row31052 (h : Context G e A B 39596) (aux : Nat → Prop) :
    val e A B aux 154 → ¬ val e A B aux 156 → ¬ val e A B aux 157 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,6,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 30 (face ⟨1,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 32 (face ⟨1,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 33 (face (rev ⟨1,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31052
theorem row31083 (h : Context G e A B 39596) (aux : Nat → Prop) :
    val e A B aux 52 → ¬ val e A B aux 53 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 52 (face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 51 (face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31083
theorem row31085 (h : Context G e A B 39596) (aux : Nat → Prop) :
    val e A B aux 175 → ¬ val e A B aux 176 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 52 (face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 51 (face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31085
theorem row31087 (h : Context G e A B 39596) (aux : Nat → Prop) :
    val e A B aux 58 → ¬ val e A B aux 61 → ¬ val e A B aux 65 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,5,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 57 (face ⟨0,5,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 60 (face ⟨0,5,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 64 (face (rev ⟨0,5,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31087
theorem row31118 (h : Context G e A B 39596) (aux : Nat → Prop) :
    val e A B aux 181 → ¬ val e A B aux 184 → ¬ val e A B aux 188 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,5,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 57 (face ⟨0,5,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 60 (face ⟨0,5,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 64 (face (rev ⟨0,5,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31118
end Section6Pilot.Direct39596
namespace Section6Pilot.Direct39597
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 1, 0, 1, 0, 2, 1], [0, 1, 0, 1, 0, 2, 2], [0, 1, 0, 1, 0, 2, 3], [0, 1, 0, 1, 2, 2, 1], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 1], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 0, 2, 1], [0, 1, 0, 2, 0, 2, 2], [0, 1, 0, 2, 0, 2, 3], [0, 1, 0, 2, 0, 3, 1], [0, 1, 0, 2, 0, 3, 2], [0, 1, 0, 2, 0, 3, 3], [0, 1, 0, 2, 0, 3, 4], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 1, 0, 0, 1], [0, 1, 2, 1, 0, 0, 2], [0, 1, 2, 1, 0, 0, 3], [0, 1, 2, 1, 0, 3, 1], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 2, 0, 1], [0, 1, 2, 1, 2, 0, 2], [0, 1, 2, 1, 2, 0, 3], [0, 1, 2, 1, 2, 3, 1], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 0, 1], [0, 1, 2, 1, 3, 0, 2], [0, 1, 2, 1, 3, 0, 3], [0, 1, 2, 1, 3, 0, 4], [0, 1, 2, 1, 3, 3, 1], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 1], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 2, 0, 1], [0, 1, 2, 3, 2, 0, 2], [0, 1, 2, 3, 2, 0, 3], [0, 1, 2, 3, 2, 0, 4], [0, 1, 2, 3, 2, 3, 1], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 1], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row25627 (h : Context G e A B 39597) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 16 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 15 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25627
theorem row25658 (h : Context G e A B 39597) (aux : Nat → Prop) :
    val e A B aux 105 → ¬ val e A B aux 119 → ¬ val e A B aux 106 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 15 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25658
theorem row25689 (h : Context G e A B 39597) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 49 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 48 (face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25689
theorem row25720 (h : Context G e A B 39597) (aux : Nat → Prop) :
    val e A B aux 107 → ¬ val e A B aux 152 → ¬ val e A B aux 110 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 48 (face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25720
theorem row25759 (h : Context G e A B 39597) (aux : Nat → Prop) :
    val e A B aux 11 → ¬ val e A B aux 13 → ¬ val e A B aux 14 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,6,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 10 (face ⟨1,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 12 (face ⟨1,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face (rev ⟨1,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25759
theorem row25790 (h : Context G e A B 39597) (aux : Nat → Prop) :
    val e A B aux 114 → ¬ val e A B aux 116 → ¬ val e A B aux 117 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,6,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 10 (face ⟨1,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 12 (face ⟨1,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face (rev ⟨1,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25790
theorem row25821 (h : Context G e A B 39597) (aux : Nat → Prop) :
    val e A B aux 32 → ¬ val e A B aux 33 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 32 (face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 31 (face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25821
theorem row25823 (h : Context G e A B 39597) (aux : Nat → Prop) :
    val e A B aux 135 → ¬ val e A B aux 136 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 32 (face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 31 (face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25823
theorem row25825 (h : Context G e A B 39597) (aux : Nat → Prop) :
    val e A B aux 38 → ¬ val e A B aux 41 → ¬ val e A B aux 45 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,5,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 37 (face ⟨0,5,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 40 (face ⟨0,5,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 44 (face (rev ⟨0,5,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25825
theorem row25856 (h : Context G e A B 39597) (aux : Nat → Prop) :
    val e A B aux 141 → ¬ val e A B aux 144 → ¬ val e A B aux 148 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,5,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 37 (face ⟨0,5,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 40 (face ⟨0,5,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 44 (face (rev ⟨0,5,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25856
end Section6Pilot.Direct39597
namespace Section6Pilot.Direct39664
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 0, 2, 0, 1], [0, 1, 1, 0, 2, 0, 2], [0, 1, 1, 0, 2, 0, 3], [0, 1, 1, 0, 2, 2, 1], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 1], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 3, 0, 1], [0, 1, 1, 2, 3, 0, 2], [0, 1, 1, 2, 3, 0, 3], [0, 1, 1, 2, 3, 0, 4], [0, 1, 1, 2, 3, 2, 1], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 1], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 1], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 2, 0, 1], [0, 1, 2, 0, 2, 0, 2], [0, 1, 2, 0, 2, 0, 3], [0, 1, 2, 0, 2, 3, 1], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 0, 1], [0, 1, 2, 0, 3, 0, 2], [0, 1, 2, 0, 3, 0, 3], [0, 1, 2, 0, 3, 0, 4], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 3, 2, 0, 1], [0, 1, 2, 3, 2, 0, 2], [0, 1, 2, 3, 2, 0, 3], [0, 1, 2, 3, 2, 0, 4], [0, 1, 2, 3, 2, 3, 1], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 1], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row29959 (h : Context G e A B 39664) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row29959
theorem row29990 (h : Context G e A B 39664) (aux : Nat → Prop) :
    val e A B aux 125 → ¬ val e A B aux 131 → ¬ val e A B aux 126 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row29990
theorem row30021 (h : Context G e A B 39664) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30021
theorem row30052 (h : Context G e A B 39664) (aux : Nat → Prop) :
    val e A B aux 127 → ¬ val e A B aux 129 → ¬ val e A B aux 130 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30052
theorem row30083 (h : Context G e A B 39664) (aux : Nat → Prop) :
    val e A B aux 11 → ¬ val e A B aux 96 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 95 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 10 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30083
theorem row30085 (h : Context G e A B 39664) (aux : Nat → Prop) :
    val e A B aux 134 → ¬ val e A B aux 219 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 95 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 10 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30085
theorem row30087 (h : Context G e A B 39664) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 19 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 18 (face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,4,0,1⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30087
theorem row30089 (h : Context G e A B 39664) (aux : Nat → Prop) :
    val e A B aux 135 → ¬ val e A B aux 142 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 18 (face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,4,0,1⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30089
theorem row30091 (h : Context G e A B 39664) (aux : Nat → Prop) :
    val e A B aux 45 → ¬ val e A B aux 80 → ¬ val e A B aux 46 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 44 (face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 79 (face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 45 (face (rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30091
theorem row30122 (h : Context G e A B 39664) (aux : Nat → Prop) :
    val e A B aux 168 → ¬ val e A B aux 203 → ¬ val e A B aux 169 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 44 (face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 79 (face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 45 (face (rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30122
theorem row30153 (h : Context G e A B 39664) (aux : Nat → Prop) :
    val e A B aux 47 → ¬ val e A B aux 50 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 49 (face ⟨4,5,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,5,0,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 46 (face ⟨4,5,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30153
theorem row30155 (h : Context G e A B 39664) (aux : Nat → Prop) :
    val e A B aux 170 → ¬ val e A B aux 173 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 49 (face ⟨4,5,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,5,0,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 46 (face ⟨4,5,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30155
theorem row30157 (h : Context G e A B 39664) (aux : Nat → Prop) :
    val e A B aux 48 → ¬ val e A B aux 64 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 63 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 47 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30157
theorem row30159 (h : Context G e A B 39664) (aux : Nat → Prop) :
    val e A B aux 171 → ¬ val e A B aux 187 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 63 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 47 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30159
theorem row30161 (h : Context G e A B 39664) (aux : Nat → Prop) :
    val e A B aux 71 → ¬ val e A B aux 73 → ¬ val e A B aux 78 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,6,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 70 (face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 72 (face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 77 (face (rev ⟨1,6,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30161
theorem row30192 (h : Context G e A B 39664) (aux : Nat → Prop) :
    val e A B aux 194 → ¬ val e A B aux 196 → ¬ val e A B aux 201 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,6,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 70 (face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 72 (face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 77 (face (rev ⟨1,6,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30192
end Section6Pilot.Direct39664
