import Section6Pilot.TradeIndexPairs
namespace Section6Pilot.Direct35616
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 0, 2, 1, 1], [0, 0, 1, 0, 2, 1, 2], [0, 0, 1, 0, 2, 1, 3], [0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 0, 1, 1], [0, 0, 1, 2, 0, 1, 2], [0, 0, 1, 2, 0, 1, 3], [0, 0, 1, 2, 0, 2, 1], [0, 0, 1, 2, 0, 2, 2], [0, 0, 1, 2, 0, 2, 3], [0, 0, 1, 2, 0, 3, 1], [0, 0, 1, 2, 0, 3, 2], [0, 0, 1, 2, 0, 3, 3], [0, 0, 1, 2, 0, 3, 4], [0, 0, 1, 2, 3, 1, 1], [0, 0, 1, 2, 3, 1, 2], [0, 0, 1, 2, 3, 1, 3], [0, 0, 1, 2, 3, 1, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 2, 0, 1], [0, 1, 0, 1, 2, 0, 2], [0, 1, 0, 1, 2, 0, 3], [0, 1, 0, 1, 2, 2, 1], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 1], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 1, 0, 1], [0, 1, 0, 2, 1, 0, 2], [0, 1, 0, 2, 1, 0, 3], [0, 1, 0, 2, 1, 2, 1], [0, 1, 0, 2, 1, 2, 2], [0, 1, 0, 2, 1, 2, 3], [0, 1, 0, 2, 1, 3, 1], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 0, 1], [0, 1, 0, 2, 3, 0, 2], [0, 1, 0, 2, 3, 0, 3], [0, 1, 0, 2, 3, 0, 4], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 0, 2, 0, 1], [0, 1, 1, 0, 2, 0, 2], [0, 1, 1, 0, 2, 0, 3], [0, 1, 1, 0, 2, 2, 1], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 1], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 0, 0, 1], [0, 1, 1, 2, 0, 0, 2], [0, 1, 1, 2, 0, 0, 3], [0, 1, 1, 2, 0, 2, 1], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 1], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 0, 1], [0, 1, 1, 2, 3, 0, 2], [0, 1, 1, 2, 3, 0, 3], [0, 1, 1, 2, 3, 0, 4], [0, 1, 1, 2, 3, 2, 1], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 1], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 1], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 1, 0, 1], [0, 1, 2, 0, 1, 0, 2], [0, 1, 2, 0, 1, 0, 3], [0, 1, 2, 0, 1, 2, 1], [0, 1, 2, 0, 1, 2, 2], [0, 1, 2, 0, 1, 2, 3], [0, 1, 2, 0, 1, 3, 1], [0, 1, 2, 0, 1, 3, 2], [0, 1, 2, 0, 1, 3, 3], [0, 1, 2, 0, 1, 3, 4], [0, 1, 2, 0, 3, 0, 1], [0, 1, 2, 0, 3, 0, 2], [0, 1, 2, 0, 3, 0, 3], [0, 1, 2, 0, 3, 0, 4], [0, 1, 2, 0, 3, 2, 1], [0, 1, 2, 0, 3, 2, 2], [0, 1, 2, 0, 3, 2, 3], [0, 1, 2, 0, 3, 2, 4], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 0, 1], [0, 1, 2, 1, 0, 0, 2], [0, 1, 2, 1, 0, 0, 3], [0, 1, 2, 1, 0, 2, 1], [0, 1, 2, 1, 0, 2, 2], [0, 1, 2, 1, 0, 2, 3], [0, 1, 2, 1, 0, 3, 1], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 3, 0, 1], [0, 1, 2, 1, 3, 0, 2], [0, 1, 2, 1, 3, 0, 3], [0, 1, 2, 1, 3, 0, 4], [0, 1, 2, 1, 3, 2, 1], [0, 1, 2, 1, 3, 2, 2], [0, 1, 2, 1, 3, 2, 3], [0, 1, 2, 1, 3, 2, 4], [0, 1, 2, 1, 3, 3, 1], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 1], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 2, 1], [0, 1, 2, 3, 0, 2, 2], [0, 1, 2, 3, 0, 2, 3], [0, 1, 2, 3, 0, 2, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 1, 0, 1], [0, 1, 2, 3, 1, 0, 2], [0, 1, 2, 3, 1, 0, 3], [0, 1, 2, 3, 1, 0, 4], [0, 1, 2, 3, 1, 2, 1], [0, 1, 2, 3, 1, 2, 2], [0, 1, 2, 3, 1, 2, 3], [0, 1, 2, 3, 1, 2, 4], [0, 1, 2, 3, 1, 3, 1], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 1], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 2, 1], [0, 1, 2, 3, 4, 2, 2], [0, 1, 2, 3, 4, 2, 3], [0, 1, 2, 3, 4, 2, 4], [0, 1, 2, 3, 4, 2, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row50666 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50666
theorem row50697 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 236 → ¬ val e A B aux 242 → ¬ val e A B aux 237 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50697
theorem row50728 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50728
theorem row50759 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 238 → ¬ val e A B aux 240 → ¬ val e A B aux 241 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50759
theorem row51038 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 49 → ¬ val e A B aux 70 → ¬ val e A B aux 50 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 48 (face ⟨1,3,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 69 (face ⟨1,3,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 49 (face (rev ⟨1,3,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51038
theorem row51069 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 283 → ¬ val e A B aux 304 → ¬ val e A B aux 284 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 48 (face ⟨1,3,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 69 (face ⟨1,3,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 49 (face (rev ⟨1,3,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51069
theorem row51100 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 51 → ¬ val e A B aux 167 → ¬ val e A B aux 54 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 50 (face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 166 (face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 53 (face (rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51100
theorem row51131 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 285 → ¬ val e A B aux 401 → ¬ val e A B aux 288 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 50 (face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 166 (face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 53 (face (rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51131
theorem row51162 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 52 → ¬ val e A B aux 169 → ¬ val e A B aux 78 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 51 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 168 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 77 (face (rev ⟨0,2,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51162
theorem row51193 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 286 → ¬ val e A B aux 403 → ¬ val e A B aux 312 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 51 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 168 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 77 (face (rev ⟨0,2,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51193
theorem row51224 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 59 → ¬ val e A B aux 69 → ¬ val e A B aux 60 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,4,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 58 (face ⟨1,4,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 68 (face ⟨1,4,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 59 (face (rev ⟨1,4,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51224
theorem row51255 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 293 → ¬ val e A B aux 303 → ¬ val e A B aux 294 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,4,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 58 (face ⟨1,4,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 68 (face ⟨1,4,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 59 (face (rev ⟨1,4,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51255
theorem row51348 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 62 → ¬ val e A B aux 203 → ¬ val e A B aux 73 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 61 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 202 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 72 (face (rev ⟨0,2,1,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51348
theorem row51379 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 296 → ¬ val e A B aux 437 → ¬ val e A B aux 307 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 61 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 202 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 72 (face (rev ⟨0,2,1,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51379
theorem row51410 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 86 → ¬ val e A B aux 134 → ¬ val e A B aux 87 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 85 (face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 133 (face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 86 (face (rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51410
theorem row51441 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 320 → ¬ val e A B aux 368 → ¬ val e A B aux 321 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 85 (face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 133 (face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 86 (face (rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51441
theorem row51472 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 88 → ¬ val e A B aux 113 → ¬ val e A B aux 91 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 87 (face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 112 (face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 90 (face (rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51472
theorem row51503 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 322 → ¬ val e A B aux 347 → ¬ val e A B aux 325 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 87 (face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 112 (face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 90 (face (rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51503
theorem row51534 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 89 → ¬ val e A B aux 115 → ¬ val e A B aux 142 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 88 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 114 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 141 (face (rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51534
theorem row51565 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 323 → ¬ val e A B aux 349 → ¬ val e A B aux 376 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 88 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 114 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 141 (face (rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51565
theorem row51596 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 96 → ¬ val e A B aux 178 → ¬ val e A B aux 97 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 95 (face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 177 (face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 96 (face (rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51596
theorem row51627 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 330 → ¬ val e A B aux 412 → ¬ val e A B aux 331 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 95 (face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 177 (face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 96 (face (rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51627
theorem row51658 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 98 → ¬ val e A B aux 109 → ¬ val e A B aux 101 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 97 (face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 108 (face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 100 (face (rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51658
theorem row51689 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 332 → ¬ val e A B aux 343 → ¬ val e A B aux 335 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 97 (face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 108 (face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 100 (face (rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51689
theorem row51720 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 99 → ¬ val e A B aux 110 → ¬ val e A B aux 186 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 98 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 109 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 185 (face (rev ⟨0,4,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51720
theorem row51751 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 333 → ¬ val e A B aux 344 → ¬ val e A B aux 420 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 98 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 109 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 185 (face (rev ⟨0,4,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51751
theorem row51782 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 123 → ¬ val e A B aux 133 → ¬ val e A B aux 124 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,4,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 122 (face ⟨1,4,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 132 (face ⟨1,4,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 123 (face (rev ⟨1,4,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51782
theorem row51813 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 357 → ¬ val e A B aux 367 → ¬ val e A B aux 358 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,4,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 122 (face ⟨1,4,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 132 (face ⟨1,4,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 123 (face (rev ⟨1,4,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51813
theorem row51906 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 126 → ¬ val e A B aux 198 → ¬ val e A B aux 137 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 125 (face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 197 (face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 136 (face (rev ⟨0,3,1,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51906
theorem row51937 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 360 → ¬ val e A B aux 432 → ¬ val e A B aux 371 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 125 (face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 197 (face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 136 (face (rev ⟨0,3,1,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51937
theorem row51968 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 150 → ¬ val e A B aux 177 → ¬ val e A B aux 151 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 149 (face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 176 (face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 150 (face (rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51968
theorem row51999 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 384 → ¬ val e A B aux 411 → ¬ val e A B aux 385 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 149 (face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 176 (face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 150 (face (rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51999
theorem row52030 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 152 → ¬ val e A B aux 163 → ¬ val e A B aux 155 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,2,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 151 (face ⟨0,4,2,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 162 (face ⟨0,4,2,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 154 (face (rev ⟨0,4,2,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row52030
theorem row52092 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 153 → ¬ val e A B aux 164 → ¬ val e A B aux 181 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 152 (face ⟨0,4,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 163 (face ⟨0,4,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 180 (face (rev ⟨0,4,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row52092
theorem row52123 (h : Context G e A B 35616) (aux : Nat → Prop) :
    val e A B aux 387 → ¬ val e A B aux 398 → ¬ val e A B aux 415 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 152 (face ⟨0,4,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 163 (face ⟨0,4,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 180 (face (rev ⟨0,4,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row52123
end Section6Pilot.Direct35616
namespace Section6Pilot.Direct35617
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 1, 0, 1, 2, 0, 1], [0, 1, 0, 1, 2, 0, 2], [0, 1, 0, 1, 2, 0, 3], [0, 1, 0, 1, 2, 2, 1], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 1], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 1, 0, 1], [0, 1, 0, 2, 1, 0, 2], [0, 1, 0, 2, 1, 0, 3], [0, 1, 0, 2, 1, 2, 1], [0, 1, 0, 2, 1, 2, 2], [0, 1, 0, 2, 1, 2, 3], [0, 1, 0, 2, 1, 3, 1], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 0, 1], [0, 1, 0, 2, 3, 0, 2], [0, 1, 0, 2, 3, 0, 3], [0, 1, 0, 2, 3, 0, 4], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 0, 2, 0, 1], [0, 1, 1, 0, 2, 0, 2], [0, 1, 1, 0, 2, 0, 3], [0, 1, 1, 0, 2, 2, 1], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 1], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 0, 0, 1], [0, 1, 1, 2, 0, 0, 2], [0, 1, 1, 2, 0, 0, 3], [0, 1, 1, 2, 0, 2, 1], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 1], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 0, 1], [0, 1, 1, 2, 3, 0, 2], [0, 1, 1, 2, 3, 0, 3], [0, 1, 1, 2, 3, 0, 4], [0, 1, 1, 2, 3, 2, 1], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 1], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 1], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 1, 0, 1], [0, 1, 2, 0, 1, 0, 2], [0, 1, 2, 0, 1, 0, 3], [0, 1, 2, 0, 1, 2, 1], [0, 1, 2, 0, 1, 2, 2], [0, 1, 2, 0, 1, 2, 3], [0, 1, 2, 0, 1, 3, 1], [0, 1, 2, 0, 1, 3, 2], [0, 1, 2, 0, 1, 3, 3], [0, 1, 2, 0, 1, 3, 4], [0, 1, 2, 0, 3, 0, 1], [0, 1, 2, 0, 3, 0, 2], [0, 1, 2, 0, 3, 0, 3], [0, 1, 2, 0, 3, 0, 4], [0, 1, 2, 0, 3, 2, 1], [0, 1, 2, 0, 3, 2, 2], [0, 1, 2, 0, 3, 2, 3], [0, 1, 2, 0, 3, 2, 4], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 0, 1], [0, 1, 2, 1, 0, 0, 2], [0, 1, 2, 1, 0, 0, 3], [0, 1, 2, 1, 0, 2, 1], [0, 1, 2, 1, 0, 2, 2], [0, 1, 2, 1, 0, 2, 3], [0, 1, 2, 1, 0, 3, 1], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 3, 0, 1], [0, 1, 2, 1, 3, 0, 2], [0, 1, 2, 1, 3, 0, 3], [0, 1, 2, 1, 3, 0, 4], [0, 1, 2, 1, 3, 2, 1], [0, 1, 2, 1, 3, 2, 2], [0, 1, 2, 1, 3, 2, 3], [0, 1, 2, 1, 3, 2, 4], [0, 1, 2, 1, 3, 3, 1], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 1], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 2, 1], [0, 1, 2, 3, 0, 2, 2], [0, 1, 2, 3, 0, 2, 3], [0, 1, 2, 3, 0, 2, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 1, 0, 1], [0, 1, 2, 3, 1, 0, 2], [0, 1, 2, 3, 1, 0, 3], [0, 1, 2, 3, 1, 0, 4], [0, 1, 2, 3, 1, 2, 1], [0, 1, 2, 3, 1, 2, 2], [0, 1, 2, 3, 1, 2, 3], [0, 1, 2, 3, 1, 2, 4], [0, 1, 2, 3, 1, 3, 1], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 1], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 2, 1], [0, 1, 2, 3, 4, 2, 2], [0, 1, 2, 3, 4, 2, 3], [0, 1, 2, 3, 4, 2, 4], [0, 1, 2, 3, 4, 2, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row44133 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 23 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨1,3,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 22 (face ⟨1,3,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨1,3,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44133
theorem row44164 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 189 → ¬ val e A B aux 210 → ¬ val e A B aux 190 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨1,3,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 22 (face ⟨1,3,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨1,3,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44164
theorem row44195 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 120 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 119 (face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44195
theorem row44226 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 191 → ¬ val e A B aux 307 → ¬ val e A B aux 194 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 119 (face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44226
theorem row44257 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 5 → ¬ val e A B aux 122 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 121 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 4 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44257
theorem row44258 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 5 → ¬ val e A B aux 31 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 30 (face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 4 (face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44258
theorem row44261 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 192 → ¬ val e A B aux 309 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 121 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 4 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44261
theorem row44262 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 192 → ¬ val e A B aux 218 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 30 (face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 4 (face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44262
theorem row44264 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 192 → ¬ val e A B aux 368 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 180 (face ⟨0,2,1,3⟩ 1 3 2 4) (by decide) (by decide +kernel)).mpr (rainbow (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 4 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44264
theorem row44265 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 22 → ¬ val e A B aux 13 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,4,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨1,4,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 21 (face ⟨1,4,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 12 (face (rev ⟨1,4,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44265
theorem row44296 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 199 → ¬ val e A B aux 209 → ¬ val e A B aux 200 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,4,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨1,4,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 21 (face ⟨1,4,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 12 (face (rev ⟨1,4,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44296
theorem row44327 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 14 → ¬ val e A B aux 154 → ¬ val e A B aux 17 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face ⟨0,2,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 153 (face ⟨0,2,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 16 (face (rev ⟨0,2,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44327
theorem row44358 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 201 → ¬ val e A B aux 341 → ¬ val e A B aux 204 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face ⟨0,2,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 153 (face ⟨0,2,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 16 (face (rev ⟨0,2,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44358
theorem row44389 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 15 → ¬ val e A B aux 156 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 155 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 14 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44389
theorem row44390 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 15 → ¬ val e A B aux 26 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 25 (face ⟨1,4,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,4,0,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 14 (face ⟨1,4,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44390
theorem row44392 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 15 → ¬ val e A B aux 175 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 174 (face ⟨0,2,1,4⟩ 1 3 2 4) (by decide) (by decide +kernel)).mpr (rainbow (r := ⟨0,2,1,4⟩) h (by decide) (by decide) (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 14 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44392
theorem row44393 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 202 → ¬ val e A B aux 343 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 155 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 14 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44393
theorem row44394 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 202 → ¬ val e A B aux 213 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 25 (face ⟨1,4,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,4,0,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 14 (face ⟨1,4,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44394
theorem row44396 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 202 → ¬ val e A B aux 362 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 174 (face ⟨0,2,1,4⟩ 1 3 2 4) (by decide) (by decide +kernel)).mpr (rainbow (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide) (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 14 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44396
theorem row44397 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 39 → ¬ val e A B aux 87 → ¬ val e A B aux 40 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 38 (face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 86 (face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 39 (face (rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44397
theorem row44428 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 226 → ¬ val e A B aux 274 → ¬ val e A B aux 227 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 38 (face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 86 (face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 39 (face (rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44428
theorem row44459 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 41 → ¬ val e A B aux 66 → ¬ val e A B aux 44 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 40 (face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 65 (face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 43 (face (rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44459
theorem row44490 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 228 → ¬ val e A B aux 253 → ¬ val e A B aux 231 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 40 (face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 65 (face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 43 (face (rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44490
theorem row44521 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 42 → ¬ val e A B aux 68 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 67 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 41 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44521
theorem row44522 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 42 → ¬ val e A B aux 95 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 94 (face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 41 (face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44522
theorem row44524 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 42 → ¬ val e A B aux 181 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 180 (face ⟨0,3,1,2⟩ 1 3 2 4) (by decide) (by decide +kernel)).mpr (rainbow (r := ⟨0,3,1,2⟩) h (by decide) (by decide) (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 41 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44524
theorem row44525 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 229 → ¬ val e A B aux 255 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 67 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 41 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44525
theorem row44526 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 229 → ¬ val e A B aux 282 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 94 (face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 41 (face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44526
theorem row44529 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 49 → ¬ val e A B aux 131 → ¬ val e A B aux 50 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 48 (face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 130 (face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 49 (face (rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44529
theorem row44560 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 236 → ¬ val e A B aux 318 → ¬ val e A B aux 237 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 48 (face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 130 (face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 49 (face (rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44560
theorem row44591 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 51 → ¬ val e A B aux 62 → ¬ val e A B aux 54 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 50 (face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 61 (face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 53 (face (rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44591
theorem row44622 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 238 → ¬ val e A B aux 249 → ¬ val e A B aux 241 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 50 (face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 61 (face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 53 (face (rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44622
theorem row44653 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 52 → ¬ val e A B aux 63 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 62 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 51 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44653
theorem row44654 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 52 → ¬ val e A B aux 139 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 138 (face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 51 (face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44654
theorem row44656 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 52 → ¬ val e A B aux 175 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 174 (face ⟨0,4,1,2⟩ 1 3 2 4) (by decide) (by decide +kernel)).mpr (rainbow (r := ⟨0,4,1,2⟩) h (by decide) (by decide) (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 51 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44656
theorem row44657 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 239 → ¬ val e A B aux 250 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 62 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 51 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44657
theorem row44658 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 239 → ¬ val e A B aux 326 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 138 (face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 51 (face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44658
theorem row44660 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 239 → ¬ val e A B aux 362 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 174 (face ⟨0,4,1,2⟩ 1 3 2 4) (by decide) (by decide +kernel)).mpr (rainbow (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 51 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44660
theorem row44661 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 76 → ¬ val e A B aux 86 → ¬ val e A B aux 77 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,4,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 75 (face ⟨1,4,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 85 (face ⟨1,4,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 76 (face (rev ⟨1,4,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44661
theorem row44692 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 263 → ¬ val e A B aux 273 → ¬ val e A B aux 264 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,4,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 75 (face ⟨1,4,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 85 (face ⟨1,4,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 76 (face (rev ⟨1,4,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44692
theorem row44723 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 78 → ¬ val e A B aux 150 → ¬ val e A B aux 81 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,2,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 77 (face ⟨0,3,2,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 149 (face ⟨0,3,2,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 80 (face (rev ⟨0,3,2,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44723
theorem row44754 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 265 → ¬ val e A B aux 337 → ¬ val e A B aux 268 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,2,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 77 (face ⟨0,3,2,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 149 (face ⟨0,3,2,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 80 (face (rev ⟨0,3,2,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44754
theorem row44785 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 79 → ¬ val e A B aux 151 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 150 (face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 78 (face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44785
theorem row44786 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 79 → ¬ val e A B aux 90 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 89 (face ⟨1,4,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,4,0,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 78 (face ⟨1,4,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44786
theorem row44789 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 266 → ¬ val e A B aux 338 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 150 (face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 78 (face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44789
theorem row44790 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 266 → ¬ val e A B aux 277 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 89 (face ⟨1,4,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,4,0,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 78 (face ⟨1,4,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row44790
theorem row44793 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 103 → ¬ val e A B aux 130 → ¬ val e A B aux 104 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 102 (face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 129 (face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 103 (face (rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44793
theorem row44824 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 290 → ¬ val e A B aux 317 → ¬ val e A B aux 291 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 102 (face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 129 (face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 103 (face (rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44824
theorem row44855 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 105 → ¬ val e A B aux 116 → ¬ val e A B aux 108 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,2,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 104 (face ⟨0,4,2,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 115 (face ⟨0,4,2,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 107 (face (rev ⟨0,4,2,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44855
theorem row44886 (h : Context G e A B 35617) (aux : Nat → Prop) :
    val e A B aux 292 → ¬ val e A B aux 303 → ¬ val e A B aux 295 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,2,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 104 (face ⟨0,4,2,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 115 (face ⟨0,4,2,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 107 (face (rev ⟨0,4,2,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44886
end Section6Pilot.Direct35617
namespace Section6Pilot.Direct35618
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 0, 2, 1, 1], [0, 0, 1, 0, 2, 1, 2], [0, 0, 1, 0, 2, 1, 3], [0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 0, 1, 1], [0, 0, 1, 2, 0, 1, 2], [0, 0, 1, 2, 0, 1, 3], [0, 0, 1, 2, 0, 2, 1], [0, 0, 1, 2, 0, 2, 2], [0, 0, 1, 2, 0, 2, 3], [0, 0, 1, 2, 0, 3, 1], [0, 0, 1, 2, 0, 3, 2], [0, 0, 1, 2, 0, 3, 3], [0, 0, 1, 2, 0, 3, 4], [0, 0, 1, 2, 3, 1, 1], [0, 0, 1, 2, 3, 1, 2], [0, 0, 1, 2, 3, 1, 3], [0, 0, 1, 2, 3, 1, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 1, 0, 2, 0, 1], [0, 1, 1, 0, 2, 0, 2], [0, 1, 1, 0, 2, 0, 3], [0, 1, 1, 0, 2, 2, 1], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 1], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 0, 0, 1], [0, 1, 1, 2, 0, 0, 2], [0, 1, 1, 2, 0, 0, 3], [0, 1, 1, 2, 0, 2, 1], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 1], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 0, 1], [0, 1, 1, 2, 3, 0, 2], [0, 1, 1, 2, 3, 0, 3], [0, 1, 1, 2, 3, 0, 4], [0, 1, 1, 2, 3, 2, 1], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 1], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 1], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 1, 0, 1], [0, 1, 2, 0, 1, 0, 2], [0, 1, 2, 0, 1, 0, 3], [0, 1, 2, 0, 1, 2, 1], [0, 1, 2, 0, 1, 2, 2], [0, 1, 2, 0, 1, 2, 3], [0, 1, 2, 0, 1, 3, 1], [0, 1, 2, 0, 1, 3, 2], [0, 1, 2, 0, 1, 3, 3], [0, 1, 2, 0, 1, 3, 4], [0, 1, 2, 0, 3, 0, 1], [0, 1, 2, 0, 3, 0, 2], [0, 1, 2, 0, 3, 0, 3], [0, 1, 2, 0, 3, 0, 4], [0, 1, 2, 0, 3, 2, 1], [0, 1, 2, 0, 3, 2, 2], [0, 1, 2, 0, 3, 2, 3], [0, 1, 2, 0, 3, 2, 4], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 0, 1], [0, 1, 2, 1, 0, 0, 2], [0, 1, 2, 1, 0, 0, 3], [0, 1, 2, 1, 0, 2, 1], [0, 1, 2, 1, 0, 2, 2], [0, 1, 2, 1, 0, 2, 3], [0, 1, 2, 1, 0, 3, 1], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 3, 0, 1], [0, 1, 2, 1, 3, 0, 2], [0, 1, 2, 1, 3, 0, 3], [0, 1, 2, 1, 3, 0, 4], [0, 1, 2, 1, 3, 2, 1], [0, 1, 2, 1, 3, 2, 2], [0, 1, 2, 1, 3, 2, 3], [0, 1, 2, 1, 3, 2, 4], [0, 1, 2, 1, 3, 3, 1], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 1], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 2, 1], [0, 1, 2, 3, 0, 2, 2], [0, 1, 2, 3, 0, 2, 3], [0, 1, 2, 3, 0, 2, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 1, 0, 1], [0, 1, 2, 3, 1, 0, 2], [0, 1, 2, 3, 1, 0, 3], [0, 1, 2, 3, 1, 0, 4], [0, 1, 2, 3, 1, 2, 1], [0, 1, 2, 3, 1, 2, 2], [0, 1, 2, 3, 1, 2, 3], [0, 1, 2, 3, 1, 2, 4], [0, 1, 2, 3, 1, 3, 1], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 1], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 2, 1], [0, 1, 2, 3, 4, 2, 2], [0, 1, 2, 3, 4, 2, 3], [0, 1, 2, 3, 4, 2, 4], [0, 1, 2, 3, 4, 2, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row42817 (h : Context G e A B 35618) (aux : Nat → Prop) :
    val e A B aux 78 → ¬ val e A B aux 81 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 80 (face ⟨2,5,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,5,0,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 77 (face ⟨2,5,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row42817
theorem row42819 (h : Context G e A B 35618) (aux : Nat → Prop) :
    val e A B aux 265 → ¬ val e A B aux 268 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 80 (face ⟨2,5,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,5,0,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 77 (face ⟨2,5,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row42819
theorem row42945 (h : Context G e A B 35618) (aux : Nat → Prop) :
    val e A B aux 105 → ¬ val e A B aux 108 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 107 (face ⟨2,5,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,5,0,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 104 (face ⟨2,5,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row42945
theorem row42947 (h : Context G e A B 35618) (aux : Nat → Prop) :
    val e A B aux 292 → ¬ val e A B aux 295 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 107 (face ⟨2,5,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,5,0,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 104 (face ⟨2,5,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row42947
end Section6Pilot.Direct35618
namespace Section6Pilot.Direct35619
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 1, 1, 0, 2, 0, 1], [0, 1, 1, 0, 2, 0, 2], [0, 1, 1, 0, 2, 0, 3], [0, 1, 1, 0, 2, 2, 1], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 1], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 0, 0, 1], [0, 1, 1, 2, 0, 0, 2], [0, 1, 1, 2, 0, 0, 3], [0, 1, 1, 2, 0, 2, 1], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 1], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 0, 1], [0, 1, 1, 2, 3, 0, 2], [0, 1, 1, 2, 3, 0, 3], [0, 1, 1, 2, 3, 0, 4], [0, 1, 1, 2, 3, 2, 1], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 1], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 1], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 1, 0, 1], [0, 1, 2, 0, 1, 0, 2], [0, 1, 2, 0, 1, 0, 3], [0, 1, 2, 0, 1, 2, 1], [0, 1, 2, 0, 1, 2, 2], [0, 1, 2, 0, 1, 2, 3], [0, 1, 2, 0, 1, 3, 1], [0, 1, 2, 0, 1, 3, 2], [0, 1, 2, 0, 1, 3, 3], [0, 1, 2, 0, 1, 3, 4], [0, 1, 2, 0, 3, 0, 1], [0, 1, 2, 0, 3, 0, 2], [0, 1, 2, 0, 3, 0, 3], [0, 1, 2, 0, 3, 0, 4], [0, 1, 2, 0, 3, 2, 1], [0, 1, 2, 0, 3, 2, 2], [0, 1, 2, 0, 3, 2, 3], [0, 1, 2, 0, 3, 2, 4], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 0, 1], [0, 1, 2, 1, 0, 0, 2], [0, 1, 2, 1, 0, 0, 3], [0, 1, 2, 1, 0, 2, 1], [0, 1, 2, 1, 0, 2, 2], [0, 1, 2, 1, 0, 2, 3], [0, 1, 2, 1, 0, 3, 1], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 3, 0, 1], [0, 1, 2, 1, 3, 0, 2], [0, 1, 2, 1, 3, 0, 3], [0, 1, 2, 1, 3, 0, 4], [0, 1, 2, 1, 3, 2, 1], [0, 1, 2, 1, 3, 2, 2], [0, 1, 2, 1, 3, 2, 3], [0, 1, 2, 1, 3, 2, 4], [0, 1, 2, 1, 3, 3, 1], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 1], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 2, 1], [0, 1, 2, 3, 0, 2, 2], [0, 1, 2, 3, 0, 2, 3], [0, 1, 2, 3, 0, 2, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 1, 0, 1], [0, 1, 2, 3, 1, 0, 2], [0, 1, 2, 3, 1, 0, 3], [0, 1, 2, 3, 1, 0, 4], [0, 1, 2, 3, 1, 2, 1], [0, 1, 2, 3, 1, 2, 2], [0, 1, 2, 3, 1, 2, 3], [0, 1, 2, 3, 1, 2, 4], [0, 1, 2, 3, 1, 3, 1], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 1], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 2, 1], [0, 1, 2, 3, 4, 2, 2], [0, 1, 2, 3, 4, 2, 3], [0, 1, 2, 3, 4, 2, 4], [0, 1, 2, 3, 4, 2, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row36418 (h : Context G e A B 35619) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 94 → ¬ val e A B aux 13 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 93 (face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 12 (face (rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36418
theorem row36449 (h : Context G e A B 35619) (aux : Nat → Prop) :
    val e A B aux 162 → ¬ val e A B aux 244 → ¬ val e A B aux 163 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 93 (face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 12 (face (rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36449
theorem row36612 (h : Context G e A B 35619) (aux : Nat → Prop) :
    val e A B aux 41 → ¬ val e A B aux 44 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 43 (face ⟨2,5,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,5,0,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 40 (face ⟨2,5,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row36612
theorem row36624 (h : Context G e A B 35619) (aux : Nat → Prop) :
    val e A B aux 66 → ¬ val e A B aux 93 → ¬ val e A B aux 67 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 65 (face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 92 (face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 66 (face (rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36624
theorem row36655 (h : Context G e A B 35619) (aux : Nat → Prop) :
    val e A B aux 216 → ¬ val e A B aux 243 → ¬ val e A B aux 217 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 65 (face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 92 (face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 66 (face (rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36655
theorem row36686 (h : Context G e A B 35619) (aux : Nat → Prop) :
    val e A B aux 68 → ¬ val e A B aux 71 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 70 (face ⟨2,5,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,5,0,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 67 (face ⟨2,5,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row36686
theorem row36688 (h : Context G e A B 35619) (aux : Nat → Prop) :
    val e A B aux 218 → ¬ val e A B aux 221 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 70 (face ⟨2,5,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,5,0,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 67 (face ⟨2,5,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row36688
end Section6Pilot.Direct35619
