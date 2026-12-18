import Section6Pilot.TradeIndexPairs
namespace Section6Pilot.Direct112469
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 1, 0, 0, 1, 1, 2], [0, 1, 0, 0, 1, 2, 2], [0, 1, 0, 0, 1, 2, 3], [0, 1, 0, 0, 2, 1, 2], [0, 1, 0, 0, 2, 1, 3], [0, 1, 0, 0, 2, 2, 2], [0, 1, 0, 0, 2, 2, 3], [0, 1, 0, 0, 2, 3, 2], [0, 1, 0, 0, 2, 3, 3], [0, 1, 0, 0, 2, 3, 4], [0, 1, 0, 2, 1, 1, 2], [0, 1, 0, 2, 1, 1, 3], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 0, 1, 1, 2], [0, 1, 2, 0, 1, 1, 3], [0, 1, 2, 0, 1, 3, 2], [0, 1, 2, 0, 1, 3, 3], [0, 1, 2, 0, 1, 3, 4], [0, 1, 2, 0, 3, 1, 2], [0, 1, 2, 0, 3, 1, 3], [0, 1, 2, 0, 3, 1, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 2, 1, 1, 2], [0, 1, 2, 2, 1, 1, 3], [0, 1, 2, 2, 1, 3, 2], [0, 1, 2, 2, 1, 3, 3], [0, 1, 2, 2, 1, 3, 4], [0, 1, 2, 2, 3, 1, 2], [0, 1, 2, 2, 3, 1, 3], [0, 1, 2, 2, 3, 1, 4], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 1, 1, 2], [0, 1, 2, 3, 1, 1, 3], [0, 1, 2, 3, 1, 1, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row18664 (h : Context G e A B 112469) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 9 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,4,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 8 (face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨1,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18664
theorem row18695 (h : Context G e A B 112469) (aux : Nat → Prop) :
    val e A B aux 76 → ¬ val e A B aux 83 → ¬ val e A B aux 77 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,4,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 8 (face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨1,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18695
theorem row18726 (h : Context G e A B 112469) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 8 → ¬ val e A B aux 5 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨1,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨1,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 4 (face (rev ⟨1,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18726
theorem row18757 (h : Context G e A B 112469) (aux : Nat → Prop) :
    val e A B aux 78 → ¬ val e A B aux 82 → ¬ val e A B aux 79 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨1,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨1,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 4 (face (rev ⟨1,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18757
theorem row18788 (h : Context G e A B 112469) (aux : Nat → Prop) :
    val e A B aux 11 → ¬ val e A B aux 57 → ¬ val e A B aux 12 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 10 (face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 56 (face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face (rev ⟨0,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18788
theorem row18819 (h : Context G e A B 112469) (aux : Nat → Prop) :
    val e A B aux 85 → ¬ val e A B aux 131 → ¬ val e A B aux 86 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 10 (face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 56 (face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face (rev ⟨0,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18819
theorem row18850 (h : Context G e A B 112469) (aux : Nat → Prop) :
    val e A B aux 26 → ¬ val e A B aux 56 → ¬ val e A B aux 27 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 25 (face ⟨0,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 55 (face ⟨0,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 26 (face (rev ⟨0,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18850
theorem row18881 (h : Context G e A B 112469) (aux : Nat → Prop) :
    val e A B aux 100 → ¬ val e A B aux 130 → ¬ val e A B aux 101 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 25 (face ⟨0,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 55 (face ⟨0,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 26 (face (rev ⟨0,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18881
end Section6Pilot.Direct112469
namespace Section6Pilot.Direct112470
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 1], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 2, 0, 1, 1, 2], [0, 1, 2, 0, 1, 1, 3], [0, 1, 2, 0, 1, 3, 2], [0, 1, 2, 0, 1, 3, 3], [0, 1, 2, 0, 1, 3, 4], [0, 1, 2, 0, 3, 1, 2], [0, 1, 2, 0, 3, 1, 3], [0, 1, 2, 0, 3, 1, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 2, 1, 1, 2], [0, 1, 2, 2, 1, 1, 3], [0, 1, 2, 2, 1, 3, 2], [0, 1, 2, 2, 1, 3, 3], [0, 1, 2, 2, 1, 3, 4], [0, 1, 2, 2, 3, 1, 2], [0, 1, 2, 2, 3, 1, 3], [0, 1, 2, 2, 3, 1, 4], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 1, 1, 2], [0, 1, 2, 3, 1, 1, 3], [0, 1, 2, 3, 1, 1, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row16119 (h : Context G e A B 112470) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 40 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 39 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16119
theorem row16121 (h : Context G e A B 112470) (aux : Nat → Prop) :
    val e A B aux 66 → ¬ val e A B aux 105 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 39 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16121
theorem row16123 (h : Context G e A B 112470) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 41 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 40 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16123
theorem row16127 (h : Context G e A B 112470) (aux : Nat → Prop) :
    val e A B aux 67 → ¬ val e A B aux 106 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 40 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16127
theorem row16131 (h : Context G e A B 112470) (aux : Nat → Prop) :
    val e A B aux 17 → ¬ val e A B aux 47 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 46 (face ⟨0,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 16 (face ⟨0,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16131
theorem row16133 (h : Context G e A B 112470) (aux : Nat → Prop) :
    val e A B aux 82 → ¬ val e A B aux 112 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 46 (face ⟨0,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 16 (face ⟨0,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16133
end Section6Pilot.Direct112470
namespace Section6Pilot.Direct112478
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 1], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 2, 2, 1, 1, 2], [0, 1, 2, 2, 1, 1, 3], [0, 1, 2, 2, 1, 3, 2], [0, 1, 2, 2, 1, 3, 3], [0, 1, 2, 2, 1, 3, 4], [0, 1, 2, 2, 3, 1, 2], [0, 1, 2, 2, 3, 1, 3], [0, 1, 2, 2, 3, 1, 4], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 1, 1, 2], [0, 1, 2, 3, 1, 1, 3], [0, 1, 2, 3, 1, 1, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row10200 (h : Context G e A B 112478) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 25 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 24 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row10200
theorem row10202 (h : Context G e A B 112478) (aux : Nat → Prop) :
    val e A B aux 51 → ¬ val e A B aux 75 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 24 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row10202
theorem row10204 (h : Context G e A B 112478) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 26 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 25 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row10204
theorem row10208 (h : Context G e A B 112478) (aux : Nat → Prop) :
    val e A B aux 52 → ¬ val e A B aux 76 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 25 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row10208
end Section6Pilot.Direct112478
namespace Section6Pilot.Direct112546
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 3, 1, 2], [0, 1, 2, 0, 3, 1, 3], [0, 1, 2, 0, 3, 1, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 1, 2], [0, 1, 2, 3, 0, 1, 3], [0, 1, 2, 3, 0, 1, 4], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row16530 (h : Context G e A B 112546) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 3 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16530
theorem row16532 (h : Context G e A B 112546) (aux : Nat → Prop) :
    val e A B aux 71 → ¬ val e A B aux 73 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16532
theorem row16534 (h : Context G e A B 112546) (aux : Nat → Prop) :
    val e A B aux 17 → ¬ val e A B aux 36 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 35 (face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 16 (face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16534
theorem row16536 (h : Context G e A B 112546) (aux : Nat → Prop) :
    val e A B aux 87 → ¬ val e A B aux 106 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 35 (face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 16 (face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16536
end Section6Pilot.Direct112546
namespace Section6Pilot.Direct112610
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 3, 1, 2], [0, 1, 2, 0, 3, 1, 3], [0, 1, 2, 0, 3, 1, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row11807 (h : Context G e A B 112610) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 3 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row11807
theorem row11809 (h : Context G e A B 112610) (aux : Nat → Prop) :
    val e A B aux 58 → ¬ val e A B aux 60 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row11809
theorem row11811 (h : Context G e A B 112610) (aux : Nat → Prop) :
    val e A B aux 17 → ¬ val e A B aux 33 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 32 (face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 16 (face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row11811
theorem row11813 (h : Context G e A B 112610) (aux : Nat → Prop) :
    val e A B aux 74 → ¬ val e A B aux 90 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 32 (face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 16 (face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row11813
end Section6Pilot.Direct112610
namespace Section6Pilot.Direct112612
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 0, 3, 1, 2], [0, 1, 2, 0, 3, 1, 3], [0, 1, 2, 0, 3, 1, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row13924 (h : Context G e A B 112612) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 3 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13924
theorem row13926 (h : Context G e A B 112612) (aux : Nat → Prop) :
    val e A B aux 61 → ¬ val e A B aux 63 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13926
theorem row13928 (h : Context G e A B 112612) (aux : Nat → Prop) :
    val e A B aux 17 → ¬ val e A B aux 43 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 42 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 16 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13928
theorem row13930 (h : Context G e A B 112612) (aux : Nat → Prop) :
    val e A B aux 77 → ¬ val e A B aux 103 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 42 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 16 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13930
end Section6Pilot.Direct112612
namespace Section6Pilot.Direct114656
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row16477 (h : Context G e A B 114656) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 3 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16477
theorem row16479 (h : Context G e A B 114656) (aux : Nat → Prop) :
    val e A B aux 70 → ¬ val e A B aux 72 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16479
theorem row16481 (h : Context G e A B 114656) (aux : Nat → Prop) :
    val e A B aux 8 → ¬ val e A B aux 10 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 9 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16481
theorem row16483 (h : Context G e A B 114656) (aux : Nat → Prop) :
    val e A B aux 77 → ¬ val e A B aux 79 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 9 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16483
theorem row16485 (h : Context G e A B 114656) (aux : Nat → Prop) :
    val e A B aux 24 → ¬ val e A B aux 56 → ¬ val e A B aux 30 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 23 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 55 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 29 (face (rev ⟨0,2,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row16485
theorem row16516 (h : Context G e A B 114656) (aux : Nat → Prop) :
    val e A B aux 93 → ¬ val e A B aux 125 → ¬ val e A B aux 99 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 23 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 55 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 29 (face (rev ⟨0,2,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row16516
theorem row16547 (h : Context G e A B 114656) (aux : Nat → Prop) :
    val e A B aux 36 → ¬ val e A B aux 42 → ¬ val e A B aux 49 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 35 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 41 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 48 (face (rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row16547
theorem row16578 (h : Context G e A B 114656) (aux : Nat → Prop) :
    val e A B aux 105 → ¬ val e A B aux 111 → ¬ val e A B aux 118 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 35 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 41 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 48 (face (rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row16578
end Section6Pilot.Direct114656
namespace Section6Pilot.Direct114658
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row10284 (h : Context G e A B 114658) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 3 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row10284
theorem row10286 (h : Context G e A B 114658) (aux : Nat → Prop) :
    val e A B aux 51 → ¬ val e A B aux 53 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row10286
theorem row10287 (h : Context G e A B 114658) (aux : Nat → Prop) :
    val e A B aux 51 → ¬ val e A B aux 53 → ¬ val e A B aux 54 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row10287
theorem row10288 (h : Context G e A B 114658) (aux : Nat → Prop) :
    val e A B aux 17 → ¬ val e A B aux 30 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 29 (face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 16 (face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row10288
theorem row10289 (h : Context G e A B 114658) (aux : Nat → Prop) :
    val e A B aux 17 → ¬ val e A B aux 23 → ¬ val e A B aux 30 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 16 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 22 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 29 (face (rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row10289
theorem row10290 (h : Context G e A B 114658) (aux : Nat → Prop) :
    val e A B aux 67 → ¬ val e A B aux 80 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 29 (face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 16 (face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row10290
theorem row10291 (h : Context G e A B 114658) (aux : Nat → Prop) :
    val e A B aux 67 → ¬ val e A B aux 73 → ¬ val e A B aux 80 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 16 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 22 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 29 (face (rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row10291
end Section6Pilot.Direct114658
namespace Section6Pilot.Direct114662
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row6718 (h : Context G e A B 114662) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 3 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row6718
theorem row6720 (h : Context G e A B 114662) (aux : Nat → Prop) :
    val e A B aux 39 → ¬ val e A B aux 41 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row6720
end Section6Pilot.Direct114662
namespace Section6Pilot.Direct237288
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row18747 (h : Context G e A B 237288) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18747
theorem row18778 (h : Context G e A B 237288) (aux : Nat → Prop) :
    val e A B aux 73 → ¬ val e A B aux 79 → ¬ val e A B aux 74 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18778
theorem row18809 (h : Context G e A B 237288) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18809
theorem row18840 (h : Context G e A B 237288) (aux : Nat → Prop) :
    val e A B aux 75 → ¬ val e A B aux 77 → ¬ val e A B aux 78 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18840
theorem row18871 (h : Context G e A B 237288) (aux : Nat → Prop) :
    val e A B aux 11 → ¬ val e A B aux 16 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 15 (face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,4,0,1⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 10 (face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18871
theorem row18873 (h : Context G e A B 237288) (aux : Nat → Prop) :
    val e A B aux 82 → ¬ val e A B aux 87 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 15 (face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,4,0,1⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 10 (face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18873
theorem row18875 (h : Context G e A B 237288) (aux : Nat → Prop) :
    val e A B aux 26 → ¬ val e A B aux 35 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 34 (face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 25 (face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18875
theorem row18877 (h : Context G e A B 237288) (aux : Nat → Prop) :
    val e A B aux 97 → ¬ val e A B aux 106 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 34 (face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 25 (face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18877
end Section6Pilot.Direct237288
namespace Section6Pilot.Direct237304
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row13888 (h : Context G e A B 237304) (aux : Nat → Prop) :
    val e A B aux 61 → ¬ val e A B aux 67 → ¬ val e A B aux 62 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row13888
theorem row13919 (h : Context G e A B 237304) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row13919
theorem row13950 (h : Context G e A B 237304) (aux : Nat → Prop) :
    val e A B aux 63 → ¬ val e A B aux 65 → ¬ val e A B aux 66 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row13950
theorem row13981 (h : Context G e A B 237304) (aux : Nat → Prop) :
    val e A B aux 11 → ¬ val e A B aux 16 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 15 (face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,4,0,1⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 10 (face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13981
theorem row13983 (h : Context G e A B 237304) (aux : Nat → Prop) :
    val e A B aux 70 → ¬ val e A B aux 75 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 15 (face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,4,0,1⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 10 (face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13983
end Section6Pilot.Direct237304
namespace Section6Pilot.Direct237560
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row10385 (h : Context G e A B 237560) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row10385
theorem row10416 (h : Context G e A B 237560) (aux : Nat → Prop) :
    val e A B aux 51 → ¬ val e A B aux 57 → ¬ val e A B aux 52 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row10416
theorem row10447 (h : Context G e A B 237560) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row10447
theorem row10478 (h : Context G e A B 237560) (aux : Nat → Prop) :
    val e A B aux 53 → ¬ val e A B aux 55 → ¬ val e A B aux 56 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row10478
end Section6Pilot.Direct237560
namespace Section6Pilot.Direct241492
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 3, 1, 2], [0, 0, 1, 2, 3, 1, 3], [0, 0, 1, 2, 3, 1, 4], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 0, 1, 2, 2], [0, 1, 0, 0, 1, 2, 3], [0, 1, 0, 0, 2, 2, 2], [0, 1, 0, 0, 2, 2, 3], [0, 1, 0, 0, 2, 3, 2], [0, 1, 0, 0, 2, 3, 3], [0, 1, 0, 0, 2, 3, 4], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 0, 1, 2, 3], [0, 1, 2, 0, 1, 3, 3], [0, 1, 2, 0, 1, 3, 4], [0, 1, 2, 0, 3, 2, 3], [0, 1, 2, 0, 3, 2, 4], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 2, 1, 3, 3], [0, 1, 2, 2, 1, 3, 4], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 1, 2, 3], [0, 1, 2, 3, 1, 2, 4], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 2, 3], [0, 1, 2, 3, 4, 2, 4], [0, 1, 2, 3, 4, 2, 5], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row16307 (h : Context G e A B 241492) (aux : Nat → Prop) :
    val e A B aux 16 → ¬ val e A B aux 21 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 20 (face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,4,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 15 (face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16307
theorem row16309 (h : Context G e A B 241492) (aux : Nat → Prop) :
    val e A B aux 79 → ¬ val e A B aux 84 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 20 (face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,4,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 15 (face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16309
end Section6Pilot.Direct241492
namespace Section6Pilot.Direct241634
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 0, 2, 1, 2], [0, 0, 1, 0, 2, 1, 3], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 3, 1, 2], [0, 0, 1, 2, 3, 1, 3], [0, 0, 1, 2, 3, 1, 4], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 3, 2, 3], [0, 1, 2, 0, 3, 2, 4], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 3, 2, 3], [0, 1, 2, 1, 3, 2, 4], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 4, 2, 3], [0, 1, 2, 3, 4, 2, 4], [0, 1, 2, 3, 4, 2, 5], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row11776 (h : Context G e A B 241634) (aux : Nat → Prop) :
    val e A B aux 18 → ¬ val e A B aux 32 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 31 (face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 17 (face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row11776
theorem row11778 (h : Context G e A B 241634) (aux : Nat → Prop) :
    val e A B aux 70 → ¬ val e A B aux 84 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 31 (face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 17 (face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row11778
end Section6Pilot.Direct241634
namespace Section6Pilot.Direct245720
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row8926 (h : Context G e A B 245720) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 3 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row8926
theorem row8928 (h : Context G e A B 245720) (aux : Nat → Prop) :
    val e A B aux 45 → ¬ val e A B aux 47 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row8928
theorem row8929 (h : Context G e A B 245720) (aux : Nat → Prop) :
    val e A B aux 45 → ¬ val e A B aux 47 → ¬ val e A B aux 48 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row8929
theorem row8930 (h : Context G e A B 245720) (aux : Nat → Prop) :
    val e A B aux 8 → ¬ val e A B aux 14 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face ⟨2,3,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,3,0,1⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨2,3,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row8930
theorem row8931 (h : Context G e A B 245720) (aux : Nat → Prop) :
    val e A B aux 8 → ¬ val e A B aux 34 → ¬ val e A B aux 14 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,1,2,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 33 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face (rev ⟨0,1,2,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row8931
theorem row8932 (h : Context G e A B 245720) (aux : Nat → Prop) :
    val e A B aux 52 → ¬ val e A B aux 58 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face ⟨2,3,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,3,0,1⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨2,3,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row8932
theorem row8933 (h : Context G e A B 245720) (aux : Nat → Prop) :
    val e A B aux 52 → ¬ val e A B aux 78 → ¬ val e A B aux 58 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,1,2,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 33 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face (rev ⟨0,1,2,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row8933
end Section6Pilot.Direct245720
