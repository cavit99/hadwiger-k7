import C21.QuasiContraction

/-! Low-density shores in the degree-five reduction of Section 6. -/

namespace C21.Graph.DegreeFive

open FragmentEnd LocalRooted RootedSeparation SixConnectivity

variable {G : Graph}

private theorem separated_symm {U V : Finset (Fin G.n)} (h : G.Separated U V) :
    G.Separated V U := ⟨h.1.symm,fun _ ha _ hb e => h.2 _ hb _ ha e.symm⟩

/-- A low-triangle edge in a minimum counterexample gives a density-one
five-fragment. Its boundary contains both ends, its opposite side has at
least two vertices, and it contains no common neighbour of those ends. -/
theorem contractionLowShore (minimal : MinBad 7 G) (five : KConnected 5 G)
    (noHeavy : NoSeparatedHeavy G) {x y : Fin G.n} (edge : G.graph.Adj x y)
    (few : G.trianglesOn x y ≤ 3) :
    ∃ U V : Finset (Fin G.n), 2 ≤ U.card ∧ 2 ≤ V.card ∧ G.Separated U V ∧
      (G.boundary U).card = 5 ∧ x ∈ G.boundary U ∧ y ∈ G.boundary U ∧
      density G U = 1 ∧ ∀ w ∈ U, G.graph.Adj x w → ¬G.graph.Adj y w := by
  obtain ⟨H,pre,_,order,minor,four,count,lift⟩ := contractEdgeWithShoreLift edge five
  have notLight : ¬H.Bilight := by
    intro hil
    have n := four.1
    have den := minimal.1.2.2.1
    exact minimal.2 H (.inl (by omega)) ⟨by omega,hil,by omega,
      fun m => minimal.1.2.2.2 (m.trans minor)⟩
  classical
  unfold Bilight IsBilight at notLight
  push_neg at notLight
  obtain ⟨A,B,ha,hb,sep,smallA,smallB,posA,posB,_⟩ := notLight
  have collect (S T : Finset (Fin H.n)) (hs : S.Nonempty) (ht : T.Nonempty)
      (hsep : H.Separated S T) (ss : (H.boundary S).card ≤ 4)
      (sp : 4*S.card < H.incident S) :
      2 ≤ (pre S).card ∧ G.Separated (pre S) (pre T) ∧ (G.boundary (pre S)).card = 5 ∧
      x ∈ G.boundary (pre S) ∧ y ∈ G.boundary (pre S) ∧ 1 ≤ density G (pre S) ∧
      (density G (pre S) ≤ 1 → ∀ w ∈ pre S, G.graph.Adj x w → ¬G.graph.Adj y w) := by
    obtain ⟨cs,_,apart,bound,hx,hy,inc,strict⟩ := lift S T hs ht hsep ss
    refine ⟨cs ▸ two_of_positive S hs ss sp,apart,bound,hx,hy,?_,?_⟩
    · unfold density
      rw [cs]
      omega
    · intro low w hw xw yw
      have better := strict w hw xw yw
      unfold density at low
      rw [cs] at low
      omega
  obtain ⟨sa,ab,ba,xa,ya,da,na⟩ := collect A B ha hb sep smallA posA
  obtain ⟨sb,ba',bb,xb,yb,db,nb⟩ := collect B A hb ha (separated_symm sep) smallB posB
  by_cases lo : density G (pre A) ≤ 1
  · exact ⟨pre A,pre B,sa,sb,ab,ba,xa,ya,by omega,na lo⟩
  have lo' : density G (pre B) ≤ 1 := by
    by_contra high
    have nea : (pre A).Nonempty := Finset.card_pos.mp (by omega)
    have neb : (pre B).Nonempty := Finset.card_pos.mp (by omega)
    exact noHeavy (pre A) (pre B) ⟨nea,ba,pre B,neb,ab⟩ ⟨neb,bb,pre A,nea,ba'⟩ ab
      (by omega) (by omega)
  exact ⟨pre B,pre A,sb,sa,ba',bb,xb,yb,by omega,nb lo'⟩

/-- If x has only the neighbour a inside a fragment of size at least three,
and its opposite side has at least two vertices, contracting xa contradicts
minimality as soon as xa has at most three common neighbours. -/
theorem unique_forces_pair (minimal : MinBad 7 G) (five : KConnected 5 G)
    {A B : Finset (Fin G.n)} (sa : 2 ≤ A.card) (sb : 2 ≤ B.card) (sep : G.Separated A B)
    (bound : (G.boundary A).card = 5) {x a : Fin G.n} (hx : x ∈ G.boundary A)
    (ha : a ∈ A) (edge : G.graph.Adj x a)
    (unique : ∀ w ∈ A, G.graph.Adj x w → w = a) (few : G.trianglesOn x a ≤ 3) :
    A.card = 2 := by
  by_contra other
  let H := edgeContraction edge
  obtain ⟨order,minor,quasi,bilight,count⟩ := quasiFiveContraction five (by omega) sb sep bound hx ha edge unique
  change H.n + 1 = G.n at order
  have n : 4 < H.n := quasi.1.1
  change G.edges ≤ H.edges + 1 + G.trianglesOn x a at count
  have den := minimal.1.2.2.1
  exact minimal.2 H (.inl (by omega)) ⟨by omega,bilight,by omega,fun m => minimal.1.2.2.2 (m.trans minor)⟩

end C21.Graph.DegreeFive
