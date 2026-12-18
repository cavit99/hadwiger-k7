import Section6Pilot.TradeIndexPairs
namespace Section6Pilot.Direct104097
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 1, 0, 1, 0, 1, 2], [0, 1, 0, 1, 0, 2, 2], [0, 1, 0, 1, 0, 2, 3], [0, 1, 0, 1, 2, 1, 2], [0, 1, 0, 1, 2, 1, 3], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 0, 1, 2], [0, 1, 0, 2, 0, 1, 3], [0, 1, 0, 2, 0, 2, 2], [0, 1, 0, 2, 0, 2, 3], [0, 1, 0, 2, 0, 3, 2], [0, 1, 0, 2, 0, 3, 3], [0, 1, 0, 2, 0, 3, 4], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 2, 1, 2], [0, 1, 2, 0, 2, 1, 3], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 1, 2], [0, 1, 2, 0, 3, 1, 3], [0, 1, 2, 0, 3, 1, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 1, 2], [0, 1, 2, 1, 0, 1, 3], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 2, 1, 2], [0, 1, 2, 1, 2, 1, 3], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 1, 2], [0, 1, 2, 1, 3, 1, 3], [0, 1, 2, 1, 3, 1, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 1, 2], [0, 1, 2, 3, 0, 1, 3], [0, 1, 2, 3, 0, 1, 4], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 2, 1, 2], [0, 1, 2, 3, 2, 1, 3], [0, 1, 2, 3, 2, 1, 4], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row31575 (h : Context G e A B 104097) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 16 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 15 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31575
theorem row31606 (h : Context G e A B 104097) (aux : Nat → Prop) :
    val e A B aux 123 → ¬ val e A B aux 137 → ¬ val e A B aux 124 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 15 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31606
theorem row31637 (h : Context G e A B 104097) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 77 → ¬ val e A B aux 5 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 76 (face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 4 (face (rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31637
theorem row31668 (h : Context G e A B 104097) (aux : Nat → Prop) :
    val e A B aux 125 → ¬ val e A B aux 198 → ¬ val e A B aux 126 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 76 (face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 4 (face (rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31668
theorem row31707 (h : Context G e A B 104097) (aux : Nat → Prop) :
    val e A B aux 11 → ¬ val e A B aux 15 → ¬ val e A B aux 12 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 10 (face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 14 (face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face (rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31707
theorem row31738 (h : Context G e A B 104097) (aux : Nat → Prop) :
    val e A B aux 132 → ¬ val e A B aux 136 → ¬ val e A B aux 133 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 10 (face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 14 (face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face (rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31738
theorem row31777 (h : Context G e A B 104097) (aux : Nat → Prop) :
    val e A B aux 36 → ¬ val e A B aux 90 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 89 (face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 35 (face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31777
theorem row31779 (h : Context G e A B 104097) (aux : Nat → Prop) :
    val e A B aux 157 → ¬ val e A B aux 211 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 89 (face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 35 (face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31779
theorem row31781 (h : Context G e A B 104097) (aux : Nat → Prop) :
    val e A B aux 51 → ¬ val e A B aux 96 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 95 (face ⟨0,3,1,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 50 (face ⟨0,3,1,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31781
theorem row31783 (h : Context G e A B 104097) (aux : Nat → Prop) :
    val e A B aux 172 → ¬ val e A B aux 217 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 95 (face ⟨0,3,1,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 50 (face ⟨0,3,1,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31783
theorem row31785 (h : Context G e A B 104097) (aux : Nat → Prop) :
    val e A B aux 66 → ¬ val e A B aux 76 → ¬ val e A B aux 67 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 65 (face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 75 (face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 66 (face (rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31785
theorem row31816 (h : Context G e A B 104097) (aux : Nat → Prop) :
    val e A B aux 187 → ¬ val e A B aux 197 → ¬ val e A B aux 188 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 65 (face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 75 (face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 66 (face (rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31816
end Section6Pilot.Direct104097
namespace Section6Pilot.Direct104099
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 2, 1, 2], [0, 1, 2, 0, 2, 1, 3], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 1, 2], [0, 1, 2, 0, 3, 1, 3], [0, 1, 2, 0, 3, 1, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 1, 2], [0, 1, 2, 1, 0, 1, 3], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 2, 1, 2], [0, 1, 2, 1, 2, 1, 3], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 1, 2], [0, 1, 2, 1, 3, 1, 3], [0, 1, 2, 1, 3, 1, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 1, 2], [0, 1, 2, 3, 0, 1, 3], [0, 1, 2, 3, 0, 1, 4], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 2, 1, 2], [0, 1, 2, 3, 2, 1, 3], [0, 1, 2, 3, 2, 1, 4], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row22340 (h : Context G e A B 104099) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 30 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 29 (face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22340
theorem row22344 (h : Context G e A B 104099) (aux : Nat → Prop) :
    val e A B aux 92 → ¬ val e A B aux 121 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 29 (face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22344
theorem row22347 (h : Context G e A B 104099) (aux : Nat → Prop) :
    val e A B aux 6 → ¬ val e A B aux 11 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 10 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22347
theorem row22348 (h : Context G e A B 104099) (aux : Nat → Prop) :
    val e A B aux 6 → ¬ val e A B aux 60 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 59 (face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22348
theorem row22350 (h : Context G e A B 104099) (aux : Nat → Prop) :
    val e A B aux 6 → ¬ val e A B aux 81 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 80 (face ⟨0,4,1,2⟩ 1 3 2 4) (by decide) (by decide +kernel)).mpr (rainbow (r := ⟨0,4,1,2⟩) h (by decide) (by decide) (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22350
theorem row22351 (h : Context G e A B 104099) (aux : Nat → Prop) :
    val e A B aux 97 → ¬ val e A B aux 102 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 10 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22351
theorem row22352 (h : Context G e A B 104099) (aux : Nat → Prop) :
    val e A B aux 97 → ¬ val e A B aux 151 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 59 (face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22352
theorem row22354 (h : Context G e A B 104099) (aux : Nat → Prop) :
    val e A B aux 97 → ¬ val e A B aux 172 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 80 (face ⟨0,4,1,2⟩ 1 3 2 4) (by decide) (by decide +kernel)).mpr (rainbow (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22354
theorem row22355 (h : Context G e A B 104099) (aux : Nat → Prop) :
    val e A B aux 21 → ¬ val e A B aux 66 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 65 (face ⟨0,3,1,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 20 (face ⟨0,3,1,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22355
theorem row22357 (h : Context G e A B 104099) (aux : Nat → Prop) :
    val e A B aux 112 → ¬ val e A B aux 157 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 65 (face ⟨0,3,1,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 20 (face ⟨0,3,1,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22357
theorem row22359 (h : Context G e A B 104099) (aux : Nat → Prop) :
    val e A B aux 36 → ¬ val e A B aux 46 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 45 (face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,4,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 35 (face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22359
theorem row22361 (h : Context G e A B 104099) (aux : Nat → Prop) :
    val e A B aux 127 → ¬ val e A B aux 137 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 45 (face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,4,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 35 (face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22361
end Section6Pilot.Direct104099
namespace Section6Pilot.Direct104100
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 0, 1, 2, 2], [0, 0, 1, 0, 1, 2, 3], [0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 0, 1, 2], [0, 1, 0, 1, 0, 2, 2], [0, 1, 0, 1, 0, 2, 3], [0, 1, 0, 1, 2, 1, 2], [0, 1, 0, 1, 2, 1, 3], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 0, 1, 2], [0, 1, 0, 2, 0, 1, 3], [0, 1, 0, 2, 0, 2, 2], [0, 1, 0, 2, 0, 2, 3], [0, 1, 0, 2, 0, 3, 2], [0, 1, 0, 2, 0, 3, 3], [0, 1, 0, 2, 0, 3, 4], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 0, 2, 1, 2], [0, 1, 2, 0, 2, 1, 3], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 1, 2], [0, 1, 2, 0, 3, 1, 3], [0, 1, 2, 0, 3, 1, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 1, 2], [0, 1, 2, 1, 0, 1, 3], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 2, 1, 2], [0, 1, 2, 1, 2, 1, 3], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 1, 2], [0, 1, 2, 1, 3, 1, 3], [0, 1, 2, 1, 3, 1, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 1, 2], [0, 1, 2, 3, 0, 1, 3], [0, 1, 2, 3, 0, 1, 4], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 2, 1, 2], [0, 1, 2, 3, 2, 1, 3], [0, 1, 2, 3, 2, 1, 4], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row36073 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 9 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,4,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 8 (face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36073
theorem row36104 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 133 → ¬ val e A B aux 140 → ¬ val e A B aux 134 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,4,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 8 (face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36104
theorem row36135 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36135
theorem row36166 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 135 → ¬ val e A B aux 137 → ¬ val e A B aux 138 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36166
theorem row36197 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 11 → ¬ val e A B aux 109 → ¬ val e A B aux 14 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,1,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 10 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 108 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face (rev ⟨0,1,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36197
theorem row36228 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 142 → ¬ val e A B aux 240 → ¬ val e A B aux 145 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 10 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 108 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face (rev ⟨0,1,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36228
theorem row36259 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 110 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 109 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row36259
theorem row36261 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 143 → ¬ val e A B aux 241 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 109 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row36261
theorem row36263 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 32 → ¬ val e A B aux 46 → ¬ val e A B aux 33 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 31 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 45 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 32 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36263
theorem row36294 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 163 → ¬ val e A B aux 177 → ¬ val e A B aux 164 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 31 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 45 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 32 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36294
theorem row36325 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 34 → ¬ val e A B aux 87 → ¬ val e A B aux 35 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 33 (face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 86 (face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 34 (face (rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36325
theorem row36356 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 165 → ¬ val e A B aux 218 → ¬ val e A B aux 166 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 33 (face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 86 (face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 34 (face (rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36356
theorem row36387 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 36 → ¬ val e A B aux 90 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 89 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 35 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row36387
theorem row36389 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 167 → ¬ val e A B aux 221 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 89 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 35 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row36389
theorem row36391 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 41 → ¬ val e A B aux 45 → ¬ val e A B aux 42 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 40 (face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 44 (face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 41 (face (rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36391
theorem row36422 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 172 → ¬ val e A B aux 176 → ¬ val e A B aux 173 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 40 (face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 44 (face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 41 (face (rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36422
theorem row36453 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 61 → ¬ val e A B aux 106 → ¬ val e A B aux 63 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 60 (face ⟨0,3,1,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 105 (face ⟨0,3,1,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 62 (face (rev ⟨0,3,1,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36453
theorem row36484 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 192 → ¬ val e A B aux 237 → ¬ val e A B aux 194 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 60 (face ⟨0,3,1,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 105 (face ⟨0,3,1,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 62 (face (rev ⟨0,3,1,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36484
theorem row36515 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 76 → ¬ val e A B aux 86 → ¬ val e A B aux 77 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 75 (face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 85 (face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 76 (face (rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36515
theorem row36546 (h : Context G e A B 104100) (aux : Nat → Prop) :
    val e A B aux 207 → ¬ val e A B aux 217 → ¬ val e A B aux 208 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 75 (face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 85 (face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 76 (face (rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36546
end Section6Pilot.Direct104100
namespace Section6Pilot.Direct104101
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 1, 0, 1, 0, 1, 2], [0, 1, 0, 1, 0, 2, 2], [0, 1, 0, 1, 0, 2, 3], [0, 1, 0, 1, 2, 1, 2], [0, 1, 0, 1, 2, 1, 3], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 0, 1, 2], [0, 1, 0, 2, 0, 1, 3], [0, 1, 0, 2, 0, 2, 2], [0, 1, 0, 2, 0, 2, 3], [0, 1, 0, 2, 0, 3, 2], [0, 1, 0, 2, 0, 3, 3], [0, 1, 0, 2, 0, 3, 4], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 0, 2, 1, 2], [0, 1, 2, 0, 2, 1, 3], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 1, 2], [0, 1, 2, 0, 3, 1, 3], [0, 1, 2, 0, 3, 1, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 1, 2], [0, 1, 2, 1, 0, 1, 3], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 2, 1, 2], [0, 1, 2, 1, 2, 1, 3], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 1, 2], [0, 1, 2, 1, 3, 1, 3], [0, 1, 2, 1, 3, 1, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 1, 2], [0, 1, 2, 3, 0, 1, 3], [0, 1, 2, 3, 0, 1, 4], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 2, 1, 2], [0, 1, 2, 3, 2, 1, 3], [0, 1, 2, 3, 2, 1, 4], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row25873 (h : Context G e A B 104101) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 16 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 15 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25873
theorem row25904 (h : Context G e A B 104101) (aux : Nat → Prop) :
    val e A B aux 103 → ¬ val e A B aux 117 → ¬ val e A B aux 104 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 15 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25904
theorem row25935 (h : Context G e A B 104101) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 57 → ¬ val e A B aux 5 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 56 (face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 4 (face (rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25935
theorem row25966 (h : Context G e A B 104101) (aux : Nat → Prop) :
    val e A B aux 105 → ¬ val e A B aux 158 → ¬ val e A B aux 106 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 56 (face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 4 (face (rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25966
theorem row26005 (h : Context G e A B 104101) (aux : Nat → Prop) :
    val e A B aux 11 → ¬ val e A B aux 15 → ¬ val e A B aux 12 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 10 (face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 14 (face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face (rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26005
theorem row26036 (h : Context G e A B 104101) (aux : Nat → Prop) :
    val e A B aux 112 → ¬ val e A B aux 116 → ¬ val e A B aux 113 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 10 (face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 14 (face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face (rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26036
theorem row26067 (h : Context G e A B 104101) (aux : Nat → Prop) :
    val e A B aux 31 → ¬ val e A B aux 76 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 75 (face ⟨0,3,1,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 30 (face ⟨0,3,1,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26067
theorem row26069 (h : Context G e A B 104101) (aux : Nat → Prop) :
    val e A B aux 132 → ¬ val e A B aux 177 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 75 (face ⟨0,3,1,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 30 (face ⟨0,3,1,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26069
theorem row26071 (h : Context G e A B 104101) (aux : Nat → Prop) :
    val e A B aux 46 → ¬ val e A B aux 56 → ¬ val e A B aux 47 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 45 (face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 55 (face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 46 (face (rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26071
theorem row26102 (h : Context G e A B 104101) (aux : Nat → Prop) :
    val e A B aux 147 → ¬ val e A B aux 157 → ¬ val e A B aux 148 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 45 (face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 55 (face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 46 (face (rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26102
end Section6Pilot.Direct104101
namespace Section6Pilot.Direct104108
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 0, 1, 2], [0, 1, 0, 1, 0, 2, 2], [0, 1, 0, 1, 0, 2, 3], [0, 1, 0, 1, 2, 1, 2], [0, 1, 0, 1, 2, 1, 3], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 0, 1, 2], [0, 1, 0, 2, 0, 1, 3], [0, 1, 0, 2, 0, 2, 2], [0, 1, 0, 2, 0, 2, 3], [0, 1, 0, 2, 0, 3, 2], [0, 1, 0, 2, 0, 3, 3], [0, 1, 0, 2, 0, 3, 4], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 1, 0, 1, 2], [0, 1, 2, 1, 0, 1, 3], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 2, 1, 2], [0, 1, 2, 1, 2, 1, 3], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 1, 2], [0, 1, 2, 1, 3, 1, 3], [0, 1, 2, 1, 3, 1, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 1, 2], [0, 1, 2, 3, 0, 1, 3], [0, 1, 2, 3, 0, 1, 4], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 2, 1, 2], [0, 1, 2, 3, 2, 1, 3], [0, 1, 2, 3, 2, 1, 4], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row30654 (h : Context G e A B 104108) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 84 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 83 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30654
theorem row30656 (h : Context G e A B 104108) (aux : Nat → Prop) :
    val e A B aux 107 → ¬ val e A B aux 190 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 83 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30656
theorem row30658 (h : Context G e A B 104108) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 85 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 84 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30658
theorem row30660 (h : Context G e A B 104108) (aux : Nat → Prop) :
    val e A B aux 108 → ¬ val e A B aux 191 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 84 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30660
theorem row30662 (h : Context G e A B 104108) (aux : Nat → Prop) :
    val e A B aux 22 → ¬ val e A B aux 36 → ¬ val e A B aux 23 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 21 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 35 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 22 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30662
theorem row30693 (h : Context G e A B 104108) (aux : Nat → Prop) :
    val e A B aux 128 → ¬ val e A B aux 142 → ¬ val e A B aux 129 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 21 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 35 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 22 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30693
theorem row30724 (h : Context G e A B 104108) (aux : Nat → Prop) :
    val e A B aux 24 → ¬ val e A B aux 62 → ¬ val e A B aux 25 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 23 (face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 61 (face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 24 (face (rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30724
theorem row30755 (h : Context G e A B 104108) (aux : Nat → Prop) :
    val e A B aux 130 → ¬ val e A B aux 168 → ¬ val e A B aux 131 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 23 (face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 61 (face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 24 (face (rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30755
theorem row30794 (h : Context G e A B 104108) (aux : Nat → Prop) :
    val e A B aux 31 → ¬ val e A B aux 35 → ¬ val e A B aux 32 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 30 (face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 34 (face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 31 (face (rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30794
theorem row30825 (h : Context G e A B 104108) (aux : Nat → Prop) :
    val e A B aux 137 → ¬ val e A B aux 141 → ¬ val e A B aux 138 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 30 (face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 34 (face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 31 (face (rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30825
theorem row30856 (h : Context G e A B 104108) (aux : Nat → Prop) :
    val e A B aux 51 → ¬ val e A B aux 61 → ¬ val e A B aux 52 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 50 (face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 60 (face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 51 (face (rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30856
theorem row30887 (h : Context G e A B 104108) (aux : Nat → Prop) :
    val e A B aux 157 → ¬ val e A B aux 167 → ¬ val e A B aux 158 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 50 (face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 60 (face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 51 (face (rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30887
end Section6Pilot.Direct104108
namespace Section6Pilot.Direct104109
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 1, 0, 1, 0, 1, 2], [0, 1, 0, 1, 0, 2, 2], [0, 1, 0, 1, 0, 2, 3], [0, 1, 0, 1, 2, 1, 2], [0, 1, 0, 1, 2, 1, 3], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 0, 1, 2], [0, 1, 0, 2, 0, 1, 3], [0, 1, 0, 2, 0, 2, 2], [0, 1, 0, 2, 0, 2, 3], [0, 1, 0, 2, 0, 3, 2], [0, 1, 0, 2, 0, 3, 3], [0, 1, 0, 2, 0, 3, 4], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 1, 0, 1, 2], [0, 1, 2, 1, 0, 1, 3], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 2, 1, 2], [0, 1, 2, 1, 2, 1, 3], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 1, 2], [0, 1, 2, 1, 3, 1, 3], [0, 1, 2, 1, 3, 1, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 1, 2], [0, 1, 2, 3, 0, 1, 3], [0, 1, 2, 3, 0, 1, 4], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 2, 1, 2], [0, 1, 2, 3, 2, 1, 3], [0, 1, 2, 3, 2, 1, 4], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row21686 (h : Context G e A B 104109) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 16 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 15 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row21686
theorem row21717 (h : Context G e A B 104109) (aux : Nat → Prop) :
    val e A B aux 88 → ¬ val e A B aux 102 → ¬ val e A B aux 89 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 15 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row21717
theorem row21748 (h : Context G e A B 104109) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 42 → ¬ val e A B aux 5 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 41 (face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 4 (face (rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row21748
theorem row21779 (h : Context G e A B 104109) (aux : Nat → Prop) :
    val e A B aux 90 → ¬ val e A B aux 128 → ¬ val e A B aux 91 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 41 (face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 4 (face (rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row21779
theorem row21818 (h : Context G e A B 104109) (aux : Nat → Prop) :
    val e A B aux 11 → ¬ val e A B aux 15 → ¬ val e A B aux 12 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 10 (face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 14 (face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face (rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row21818
theorem row21849 (h : Context G e A B 104109) (aux : Nat → Prop) :
    val e A B aux 97 → ¬ val e A B aux 101 → ¬ val e A B aux 98 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 10 (face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 14 (face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face (rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row21849
theorem row21880 (h : Context G e A B 104109) (aux : Nat → Prop) :
    val e A B aux 31 → ¬ val e A B aux 41 → ¬ val e A B aux 32 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 30 (face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 40 (face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 31 (face (rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row21880
theorem row21911 (h : Context G e A B 104109) (aux : Nat → Prop) :
    val e A B aux 117 → ¬ val e A B aux 127 → ¬ val e A B aux 118 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 30 (face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 40 (face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 31 (face (rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row21911
end Section6Pilot.Direct104109
namespace Section6Pilot.Direct104168
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 2, 1, 2], [0, 1, 0, 1, 2, 1, 3], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 1, 2, 1, 2], [0, 1, 2, 1, 2, 1, 3], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 1, 2], [0, 1, 2, 1, 3, 1, 3], [0, 1, 2, 1, 3, 1, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 2, 1, 2], [0, 1, 2, 3, 2, 1, 3], [0, 1, 2, 3, 2, 1, 4], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row25293 (h : Context G e A B 104168) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25293
theorem row25355 (h : Context G e A B 104168) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25355
theorem row25386 (h : Context G e A B 104168) (aux : Nat → Prop) :
    val e A B aux 105 → ¬ val e A B aux 107 → ¬ val e A B aux 108 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25386
theorem row25417 (h : Context G e A B 104168) (aux : Nat → Prop) :
    val e A B aux 11 → ¬ val e A B aux 79 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 78 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 10 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25417
theorem row25419 (h : Context G e A B 104168) (aux : Nat → Prop) :
    val e A B aux 112 → ¬ val e A B aux 180 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 78 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 10 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25419
theorem row25421 (h : Context G e A B 104168) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 19 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 18 (face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,4,0,1⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25421
theorem row25423 (h : Context G e A B 104168) (aux : Nat → Prop) :
    val e A B aux 113 → ¬ val e A B aux 120 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 18 (face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,4,0,1⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25423
theorem row25425 (h : Context G e A B 104168) (aux : Nat → Prop) :
    val e A B aux 31 → ¬ val e A B aux 67 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 66 (face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 30 (face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25425
theorem row25427 (h : Context G e A B 104168) (aux : Nat → Prop) :
    val e A B aux 132 → ¬ val e A B aux 168 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 66 (face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 30 (face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25427
theorem row25429 (h : Context G e A B 104168) (aux : Nat → Prop) :
    val e A B aux 33 → ¬ val e A B aux 45 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 44 (face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 32 (face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25429
theorem row25431 (h : Context G e A B 104168) (aux : Nat → Prop) :
    val e A B aux 134 → ¬ val e A B aux 146 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 44 (face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 32 (face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25431
end Section6Pilot.Direct104168
namespace Section6Pilot.Direct104172
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 2, 1, 2], [0, 1, 0, 1, 2, 1, 3], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 1, 2, 1, 2], [0, 1, 2, 1, 2, 1, 3], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 1, 2], [0, 1, 2, 1, 3, 1, 3], [0, 1, 2, 1, 3, 1, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 2, 1, 2], [0, 1, 2, 3, 2, 1, 3], [0, 1, 2, 3, 2, 1, 4], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row22355 (h : Context G e A B 104172) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 59 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 58 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22355
theorem row22357 (h : Context G e A B 104172) (aux : Nat → Prop) :
    val e A B aux 82 → ¬ val e A B aux 140 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 58 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22357
theorem row22359 (h : Context G e A B 104172) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 60 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 59 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22359
theorem row22363 (h : Context G e A B 104172) (aux : Nat → Prop) :
    val e A B aux 83 → ¬ val e A B aux 141 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 59 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22363
theorem row22367 (h : Context G e A B 104172) (aux : Nat → Prop) :
    val e A B aux 21 → ¬ val e A B aux 47 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 46 (face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 20 (face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22367
theorem row22369 (h : Context G e A B 104172) (aux : Nat → Prop) :
    val e A B aux 102 → ¬ val e A B aux 128 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 46 (face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 20 (face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22369
theorem row22371 (h : Context G e A B 104172) (aux : Nat → Prop) :
    val e A B aux 23 → ¬ val e A B aux 50 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 49 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 22 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22371
theorem row22375 (h : Context G e A B 104172) (aux : Nat → Prop) :
    val e A B aux 104 → ¬ val e A B aux 131 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 49 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 22 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22375
end Section6Pilot.Direct104172
