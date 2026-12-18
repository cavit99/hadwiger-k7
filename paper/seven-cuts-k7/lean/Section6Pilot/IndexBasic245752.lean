import Section6Pilot.IndexBasicInit
namespace Section6Pilot.IndexBasic.Mask245752
open C21 C21.Graph Finset Family Section6Pilot.Membership
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def ws : List Word := [[0, 0, 0, 1, 2, 2, 1],
  [0, 0, 0, 1, 2, 2, 2],
  [0, 0, 0, 1, 2, 2, 3],
  [0, 0, 0, 1, 2, 3, 1],
  [0, 0, 0, 1, 2, 3, 2],
  [0, 0, 0, 1, 2, 3, 3],
  [0, 0, 0, 1, 2, 3, 4],
  [0, 0, 1, 2, 3, 3, 2],
  [0, 0, 1, 2, 3, 3, 3],
  [0, 0, 1, 2, 3, 3, 4],
  [0, 0, 1, 2, 3, 4, 2],
  [0, 0, 1, 2, 3, 4, 3],
  [0, 0, 1, 2, 3, 4, 4],
  [0, 0, 1, 2, 3, 4, 5],
  [0, 1, 0, 2, 3, 3, 2],
  [0, 1, 0, 2, 3, 3, 3],
  [0, 1, 0, 2, 3, 3, 4],
  [0, 1, 0, 2, 3, 4, 2],
  [0, 1, 0, 2, 3, 4, 3],
  [0, 1, 0, 2, 3, 4, 4],
  [0, 1, 0, 2, 3, 4, 5],
  [0, 1, 1, 2, 3, 3, 2],
  [0, 1, 1, 2, 3, 3, 3],
  [0, 1, 1, 2, 3, 3, 4],
  [0, 1, 1, 2, 3, 4, 2],
  [0, 1, 1, 2, 3, 4, 3],
  [0, 1, 1, 2, 3, 4, 4],
  [0, 1, 1, 2, 3, 4, 5],
  [0, 1, 2, 3, 4, 4, 3],
  [0, 1, 2, 3, 4, 4, 4],
  [0, 1, 2, 3, 4, 4, 5],
  [0, 1, 2, 3, 4, 5, 3],
  [0, 1, 2, 3, 4, 5, 4],
  [0, 1, 2, 3, 4, 5, 5]]

theorem checked : valid 245752 ws = true := by decide +kernel

theorem triple : ∃ s : Finset V, 3 ≤ s.card ∧ stable 245752 s = true :=
  ⟨{0,1,2}, by decide +kernel⟩

def ps := decode ws


theorem allWords : (words 0).length = 876 := by decide +kernel

/-- All literal rows preceding spare() in FamilySAT(245752), in order.
The conjunction associates right; the row terms reduce to Fast.clause. -/
def prefixRows (v : Nat → Prop) : Prop :=

  positive v [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30] ∧
  positive v [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] ∧
  positive v [15, 16, 17, 18, 19, 20, 21, 29, 30, 31, 32, 33, 34] ∧
  positive v [8, 9, 10, 11, 12, 13, 14] ∧
  positive v [8, 9, 10, 11, 12, 13, 14, 29, 30, 31, 32, 33, 34] ∧
  positive v [15, 16, 17, 18, 19, 20, 21] ∧
  positive v [22, 23, 24, 25, 26, 27, 28] ∧
  positive v [1, 2, 3, 4, 5, 6, 7] ∧
  positive v [2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 19, 20, 21, 23, 24, 26, 27, 28, 30, 31, 33, 34] ∧
  positive v [4, 6, 7, 11, 13, 14, 18, 20, 21, 25, 27, 28, 32, 34] ∧
  positive v [4, 5, 7, 11, 12, 14, 18, 19, 21, 25, 26, 28, 32, 33] ∧
  positive v [1, 3, 8, 10, 15, 17, 22, 24, 29, 31] ∧
  positive v [3, 7, 10, 14, 17, 21, 24, 28, 31] ∧
  positive v [1, 4, 8, 11, 15, 18, 22, 25, 29, 32] ∧
  positive v [5, 12, 19, 26, 33] ∧
  positive v [6, 13, 20, 27, 34] ∧
  positive v [2, 9, 16, 23, 30] ∧
  positive v [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 63, 64] ∧
  positive v [56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] ∧
  positive v [49, 50, 51, 52, 53, 54, 55, 63, 64, 65, 66, 67, 68] ∧
  positive v [42, 43, 44, 45, 46, 47, 48] ∧
  positive v [42, 43, 44, 45, 46, 47, 48, 63, 64, 65, 66, 67, 68] ∧
  positive v [49, 50, 51, 52, 53, 54, 55] ∧
  positive v [56, 57, 58, 59, 60, 61, 62] ∧
  positive v [35, 36, 37, 38, 39, 40, 41] ∧
  positive v [36, 37, 39, 40, 41, 43, 44, 46, 47, 48, 50, 51, 53, 54, 55, 57, 58, 60, 61, 62, 64, 65, 67, 68] ∧
  positive v [38, 40, 41, 45, 47, 48, 52, 54, 55, 59, 61, 62, 66, 68] ∧
  positive v [38, 39, 41, 45, 46, 48, 52, 53, 55, 59, 60, 62, 66, 67] ∧
  positive v [35, 37, 42, 44, 49, 51, 56, 58, 63, 65] ∧
  positive v [37, 41, 44, 48, 51, 55, 58, 62, 65] ∧
  positive v [35, 38, 42, 45, 49, 52, 56, 59, 63, 66] ∧
  positive v [39, 46, 53, 60, 67] ∧
  positive v [40, 47, 54, 61, 68] ∧
  positive v [36, 43, 50, 57, 64] ∧
  (v 1 → v 35 → False) ∧
  (v 2 → v 36 → False) ∧
  (v 3 → v 37 → False) ∧
  (v 4 → v 38 → False) ∧
  (v 5 → v 39 → False) ∧
  (v 6 → v 40 → False) ∧
  (v 7 → v 41 → False) ∧
  (v 8 → v 42 → False) ∧
  (v 9 → v 43 → False) ∧
  (v 10 → v 44 → False) ∧
  (v 11 → v 45 → False) ∧
  (v 12 → v 46 → False) ∧
  (v 13 → v 47 → False) ∧
  (v 14 → v 48 → False) ∧
  (v 15 → v 49 → False) ∧
  (v 16 → v 50 → False) ∧
  (v 17 → v 51 → False) ∧
  (v 18 → v 52 → False) ∧
  (v 19 → v 53 → False) ∧
  (v 20 → v 54 → False) ∧
  (v 21 → v 55 → False) ∧
  (v 22 → v 56 → False) ∧
  (v 23 → v 57 → False) ∧
  (v 24 → v 58 → False) ∧
  (v 25 → v 59 → False) ∧
  (v 26 → v 60 → False) ∧
  (v 27 → v 61 → False) ∧
  (v 28 → v 62 → False) ∧
  (v 29 → v 63 → False) ∧
  (v 30 → v 64 → False) ∧
  (v 31 → v 65 → False) ∧
  (v 32 → v 66 → False) ∧
  (v 33 → v 67 → False) ∧
  (v 34 → v 68 → False)

theorem prefix_of_init {v : Nat → Prop} (h : Init 245752 ps v) : prefixRows v := by
  unfold prefixRows
  have len : ps.length = 34 := by decide +kernel
  have l : 0 = 0 ∨ 0 = ps.length := Or.inl rfl
  have r : 34 = 0 ∨ 34 = ps.length := Or.inr len.symm
  have e0 : row ps small 0 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30] := by decide +kernel
  refine ⟨e0 ▸ h.five 0 l, ?_⟩
  have e1 : row ps (has {0}) 0 = [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] := by decide +kernel
  refine ⟨e1 ▸ h.exactSet 0 l {0} (by decide +kernel) (by decide +kernel), ?_⟩
  have e2 : row ps (has {1}) 0 = [15, 16, 17, 18, 19, 20, 21, 29, 30, 31, 32, 33, 34] := by decide +kernel
  refine ⟨e2 ▸ h.exactSet 0 l {1} (by decide +kernel) (by decide +kernel), ?_⟩
  have e3 : row ps (has {0,1}) 0 = [8, 9, 10, 11, 12, 13, 14] := by decide +kernel
  refine ⟨e3 ▸ h.exactSet 0 l {0,1} (by decide +kernel) (by decide +kernel), ?_⟩
  have e4 : row ps (has {2}) 0 = [8, 9, 10, 11, 12, 13, 14, 29, 30, 31, 32, 33, 34] := by decide +kernel
  refine ⟨e4 ▸ h.exactSet 0 l {2} (by decide +kernel) (by decide +kernel), ?_⟩
  have e5 : row ps (has {0,2}) 0 = [15, 16, 17, 18, 19, 20, 21] := by decide +kernel
  refine ⟨e5 ▸ h.exactSet 0 l {0,2} (by decide +kernel) (by decide +kernel), ?_⟩
  have e6 : row ps (has {1,2}) 0 = [22, 23, 24, 25, 26, 27, 28] := by decide +kernel
  refine ⟨e6 ▸ h.exactSet 0 l {1,2} (by decide +kernel) (by decide +kernel), ?_⟩
  have e7 : row ps (has {0,1,2}) 0 = [1, 2, 3, 4, 5, 6, 7] := by decide +kernel
  refine ⟨e7 ▸ h.exactSet 0 l {0,1,2} (by decide +kernel) (by decide +kernel), ?_⟩
  have e8 : row ps (has {3}) 0 = [2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 19, 20, 21, 23, 24, 26, 27, 28, 30, 31, 33, 34] := by decide +kernel
  refine ⟨e8 ▸ h.exactSet 0 l {3} (by decide +kernel) (by decide +kernel), ?_⟩
  have e9 : row ps (has {4}) 0 = [4, 6, 7, 11, 13, 14, 18, 20, 21, 25, 27, 28, 32, 34] := by decide +kernel
  refine ⟨e9 ▸ h.exactSet 0 l {4} (by decide +kernel) (by decide +kernel), ?_⟩
  have e10 : row ps (has {5}) 0 = [4, 5, 7, 11, 12, 14, 18, 19, 21, 25, 26, 28, 32, 33] := by decide +kernel
  refine ⟨e10 ▸ h.exactSet 0 l {5} (by decide +kernel) (by decide +kernel), ?_⟩
  have e11 : row ps (has {4,5}) 0 = [1, 3, 8, 10, 15, 17, 22, 24, 29, 31] := by decide +kernel
  refine ⟨e11 ▸ h.exactSet 0 l {4,5} (by decide +kernel) (by decide +kernel), ?_⟩
  have e12 : row ps (has {6}) 0 = [3, 7, 10, 14, 17, 21, 24, 28, 31] := by decide +kernel
  refine ⟨e12 ▸ h.exactSet 0 l {6} (by decide +kernel) (by decide +kernel), ?_⟩
  have e13 : row ps (has {3,6}) 0 = [1, 4, 8, 11, 15, 18, 22, 25, 29, 32] := by decide +kernel
  refine ⟨e13 ▸ h.exactSet 0 l {3,6} (by decide +kernel) (by decide +kernel), ?_⟩
  have e14 : row ps (has {4,6}) 0 = [5, 12, 19, 26, 33] := by decide +kernel
  refine ⟨e14 ▸ h.exactSet 0 l {4,6} (by decide +kernel) (by decide +kernel), ?_⟩
  have e15 : row ps (has {5,6}) 0 = [6, 13, 20, 27, 34] := by decide +kernel
  refine ⟨e15 ▸ h.exactSet 0 l {5,6} (by decide +kernel) (by decide +kernel), ?_⟩
  have e16 : row ps (has {4,5,6}) 0 = [2, 9, 16, 23, 30] := by decide +kernel
  refine ⟨e16 ▸ h.exactSet 0 l {4,5,6} (by decide +kernel) (by decide +kernel), ?_⟩
  have e17 : row ps small 34 = [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 63, 64] := by decide +kernel
  refine ⟨e17 ▸ h.five 34 r, ?_⟩
  have e18 : row ps (has {0}) 34 = [56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] := by decide +kernel
  refine ⟨e18 ▸ h.exactSet 34 r {0} (by decide +kernel) (by decide +kernel), ?_⟩
  have e19 : row ps (has {1}) 34 = [49, 50, 51, 52, 53, 54, 55, 63, 64, 65, 66, 67, 68] := by decide +kernel
  refine ⟨e19 ▸ h.exactSet 34 r {1} (by decide +kernel) (by decide +kernel), ?_⟩
  have e20 : row ps (has {0,1}) 34 = [42, 43, 44, 45, 46, 47, 48] := by decide +kernel
  refine ⟨e20 ▸ h.exactSet 34 r {0,1} (by decide +kernel) (by decide +kernel), ?_⟩
  have e21 : row ps (has {2}) 34 = [42, 43, 44, 45, 46, 47, 48, 63, 64, 65, 66, 67, 68] := by decide +kernel
  refine ⟨e21 ▸ h.exactSet 34 r {2} (by decide +kernel) (by decide +kernel), ?_⟩
  have e22 : row ps (has {0,2}) 34 = [49, 50, 51, 52, 53, 54, 55] := by decide +kernel
  refine ⟨e22 ▸ h.exactSet 34 r {0,2} (by decide +kernel) (by decide +kernel), ?_⟩
  have e23 : row ps (has {1,2}) 34 = [56, 57, 58, 59, 60, 61, 62] := by decide +kernel
  refine ⟨e23 ▸ h.exactSet 34 r {1,2} (by decide +kernel) (by decide +kernel), ?_⟩
  have e24 : row ps (has {0,1,2}) 34 = [35, 36, 37, 38, 39, 40, 41] := by decide +kernel
  refine ⟨e24 ▸ h.exactSet 34 r {0,1,2} (by decide +kernel) (by decide +kernel), ?_⟩
  have e25 : row ps (has {3}) 34 = [36, 37, 39, 40, 41, 43, 44, 46, 47, 48, 50, 51, 53, 54, 55, 57, 58, 60, 61, 62, 64, 65, 67, 68] := by decide +kernel
  refine ⟨e25 ▸ h.exactSet 34 r {3} (by decide +kernel) (by decide +kernel), ?_⟩
  have e26 : row ps (has {4}) 34 = [38, 40, 41, 45, 47, 48, 52, 54, 55, 59, 61, 62, 66, 68] := by decide +kernel
  refine ⟨e26 ▸ h.exactSet 34 r {4} (by decide +kernel) (by decide +kernel), ?_⟩
  have e27 : row ps (has {5}) 34 = [38, 39, 41, 45, 46, 48, 52, 53, 55, 59, 60, 62, 66, 67] := by decide +kernel
  refine ⟨e27 ▸ h.exactSet 34 r {5} (by decide +kernel) (by decide +kernel), ?_⟩
  have e28 : row ps (has {4,5}) 34 = [35, 37, 42, 44, 49, 51, 56, 58, 63, 65] := by decide +kernel
  refine ⟨e28 ▸ h.exactSet 34 r {4,5} (by decide +kernel) (by decide +kernel), ?_⟩
  have e29 : row ps (has {6}) 34 = [37, 41, 44, 48, 51, 55, 58, 62, 65] := by decide +kernel
  refine ⟨e29 ▸ h.exactSet 34 r {6} (by decide +kernel) (by decide +kernel), ?_⟩
  have e30 : row ps (has {3,6}) 34 = [35, 38, 42, 45, 49, 52, 56, 59, 63, 66] := by decide +kernel
  refine ⟨e30 ▸ h.exactSet 34 r {3,6} (by decide +kernel) (by decide +kernel), ?_⟩
  have e31 : row ps (has {4,6}) 34 = [39, 46, 53, 60, 67] := by decide +kernel
  refine ⟨e31 ▸ h.exactSet 34 r {4,6} (by decide +kernel) (by decide +kernel), ?_⟩
  have e32 : row ps (has {5,6}) 34 = [40, 47, 54, 61, 68] := by decide +kernel
  refine ⟨e32 ▸ h.exactSet 34 r {5,6} (by decide +kernel) (by decide +kernel), ?_⟩
  have e33 : row ps (has {4,5,6}) 34 = [36, 43, 50, 57, 64] := by decide +kernel
  refine ⟨e33 ▸ h.exactSet 34 r {4,5,6} (by decide +kernel) (by decide +kernel), ?_⟩
  have neg := h.forbid
  rw [len] at neg
  refine ⟨neg 0 (by decide), ?_⟩
  refine ⟨neg 1 (by decide), ?_⟩
  refine ⟨neg 2 (by decide), ?_⟩
  refine ⟨neg 3 (by decide), ?_⟩
  refine ⟨neg 4 (by decide), ?_⟩
  refine ⟨neg 5 (by decide), ?_⟩
  refine ⟨neg 6 (by decide), ?_⟩
  refine ⟨neg 7 (by decide), ?_⟩
  refine ⟨neg 8 (by decide), ?_⟩
  refine ⟨neg 9 (by decide), ?_⟩
  refine ⟨neg 10 (by decide), ?_⟩
  refine ⟨neg 11 (by decide), ?_⟩
  refine ⟨neg 12 (by decide), ?_⟩
  refine ⟨neg 13 (by decide), ?_⟩
  refine ⟨neg 14 (by decide), ?_⟩
  refine ⟨neg 15 (by decide), ?_⟩
  refine ⟨neg 16 (by decide), ?_⟩
  refine ⟨neg 17 (by decide), ?_⟩
  refine ⟨neg 18 (by decide), ?_⟩
  refine ⟨neg 19 (by decide), ?_⟩
  refine ⟨neg 20 (by decide), ?_⟩
  refine ⟨neg 21 (by decide), ?_⟩
  refine ⟨neg 22 (by decide), ?_⟩
  refine ⟨neg 23 (by decide), ?_⟩
  refine ⟨neg 24 (by decide), ?_⟩
  refine ⟨neg 25 (by decide), ?_⟩
  refine ⟨neg 26 (by decide), ?_⟩
  refine ⟨neg 27 (by decide), ?_⟩
  refine ⟨neg 28 (by decide), ?_⟩
  refine ⟨neg 29 (by decide), ?_⟩
  refine ⟨neg 30 (by decide), ?_⟩
  refine ⟨neg 31 (by decide), ?_⟩
  refine ⟨neg 32 (by decide), ?_⟩
  exact neg 33 (by decide)

theorem literal_prefix {G : Graph} {T A B : Finset (Fin G.n)} {t : V ≃ ↥T}
    (agree : Realizes G t 245752)
    (crit : SevenColour.CriticalAt 6 G) (sep : G.Separated A B)
    (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) (ha : A.Nonempty) (hb : B.Nonempty)
    (aux : Nat → Prop) :
    prefixRows (assign ps (family G t A) (family G t B) aux) :=
  prefix_of_init (init agree checked crit sep cut ha hb triple aux)

#print axioms allWords
#print axioms literal_prefix

#print axioms checked
end Section6Pilot.IndexBasic.Mask245752
