import C21.QuasiContraction

/-! Mader's atom theorem for vertex-set families in a finite graph.
The corner argument works at arbitrary connectivity. -/

namespace C21.Graph.HelperAtom

open FragmentEnd FragmentEnd.Region

variable {G : Graph} {k : ℕ}
variable {F : Set (Finset (Fin G.n))}

/-- A fragment has a nonempty opposite shore and its minimum separator
contains some set in the prescribed family. -/
structure FamilyFragment (G : Graph) (k : ℕ) (F : Set (Finset (Fin G.n)))
    (A : Finset (Fin G.n)) : Prop where
  nonempty : A.Nonempty
  order : (G.boundary A).card = k
  opposite : ∃ W : Finset (Fin G.n), W.Nonempty ∧ G.Separated A W
  member : ∃ S ∈ F, S ⊆ G.boundary A

structure IsAtom (G : Graph) (k : ℕ) (F : Set (Finset (Fin G.n)))
    (A : Finset (Fin G.n)) : Prop extends FamilyFragment G k F A where
  minimum : ∀ U, FamilyFragment G k F U → A.card ≤ U.card

theorem exists_atom {B : Finset (Fin G.n)} (h : FamilyFragment G k F B) :
    ∃ A, IsAtom G k F A := by
  classical
  let candidate (n : ℕ) := ∃ A : Finset (Fin G.n), A.card = n ∧ FamilyFragment G k F A
  have ex : ∃ n, candidate n := ⟨B.card,B,rfl,h⟩
  obtain ⟨A,size,hA⟩ := Nat.find_spec ex
  refine ⟨A,⟨hA,?_⟩⟩
  intro U hu
  rw [size]
  exact Nat.find_min' ex (show candidate U.card from ⟨U,rfl,hu⟩)

private theorem separated_shores (P : Cut G) (i : Bool) :
    G.Separated (P.part (shore i)) (P.part (shore (!i))) := by
  refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
  · intro x hx hy
    simp only [mem_part] at hx hy
    have eq := Region.shore.inj (hx.symm.trans hy)
    cases i <;> contradiction
  · intro x hx y hy edge
    have eq := P.noCross ((mem_part _ _ _).mp hx) ((mem_part _ _ _).mp hy) edge
    cases i <;> contradiction

private theorem boundary_shore (conn : KConnected k G) (P : Cut G)
    (size : (P.part separator).card = k) (proper : ∀ i, (P.part (shore i)).Nonempty)
    (i : Bool) : G.boundary (P.part (shore i)) = P.part separator := by
  have lower := conn.2 _ _ (proper i) (proper (!i)) (separated_shores P i)
  apply Finset.eq_of_subset_of_card_le _ (size ▸ lower)
  intro x hx
  obtain ⟨outside,y,hy,edge⟩ := (mem_vertexBoundary _ _ _).mp hx
  apply (mem_part _ _ _).mpr
  cases h : P.region x with
  | separator => rfl
  | shore j =>
    have eq := P.noCross ((mem_part _ _ _).mp hy) h edge
    exact (outside ((mem_part _ _ _).mpr (h.trans (congrArg shore eq.symm)))).elim

/-- Let the false shore of P be an atom. If the separator of Q meets the atom
and contains a family member lying in the atom and its boundary, it contains
the whole atom, and at least twice the atom's size lies outside P's separator. -/
theorem maderAtom (conn : KConnected k G) (P Q : Cut G)
    (ps : (P.part separator).card = k) (qs : (Q.part separator).card = k)
    (pn : ∀ i, (P.part (shore i)).Nonempty) (qn : ∀ j, (Q.part (shore j)).Nonempty)
    (atom : IsAtom G k F (P.part (shore false)))
    {S : Finset (Fin G.n)} (member : S ∈ F) (inT : S ⊆ Q.part separator)
    (near : S ⊆ P.part (shore false) ∪ P.part separator)
    (meet : (cell P Q (shore false) separator).Nonempty) :
    P.part (shore false) ⊆ Q.part separator ∧
    2 * (P.part (shore false)).card ≤ (Q.part separator \ P.part separator).card := by
  classical
  -- Each shore of Q is itself a family-fragment.
  have shoreSize (j : Bool) : (P.part (shore false)).card ≤ (Q.part (shore j)).card := by
    have bd := boundary_shore conn Q qs qn j
    apply atom.minimum
    exact ⟨qn j,bd ▸ qs,⟨_,qn (!j),separated_shores Q j⟩,⟨S,member,bd ▸ inT⟩⟩
  have lower (i j : Bool) (hn : (cell P Q (shore i) (shore j)).Nonempty) :
      k ≤ (G.boundary (cell P Q (shore i) (shore j))).card :=
    conn.2 _ _ hn (pn (!i)) (separated_from_opposite P Q i j)
  -- A nonempty corner in the atom needs a separator strictly larger than k:
  -- otherwise its boundary is the entire corner cover and contains S.
  have strong (j : Bool) (pos : 0 < (cell P Q (shore false) (shore j)).card) :
      k < (cell P Q (shore false) separator).card + (cell P Q separator separator).card +
        (cell P Q separator (shore j)).card := by
    rw [← cover_card]
    have hn := Finset.card_pos.mp pos
    have lo := lower false j hn
    have sub := boundary_subset_cover P Q false j
    by_contra! le
    have eq := Finset.eq_of_subset_of_card_le sub (le.trans lo)
    have order : (G.boundary (cell P Q (shore false) (shore j))).card = k :=
      le_antisymm ((Finset.card_le_card sub).trans le) lo
    have hasS : S ⊆ cornerCover P Q false j := by
      intro x hx
      have hp := near hx
      have ht := (mem_part _ _ _).mp (inT hx)
      simp only [Finset.mem_union,mem_part] at hp
      simp only [cornerCover,Finset.mem_union,mem_cell]
      tauto
    have bound := atom.minimum _ ⟨hn,order,
      ⟨_,pn true,separated_from_opposite P Q false j⟩,⟨S,member,eq ▸ hasS⟩⟩
    have strict : cell P Q (shore false) (shore j) ⊂ P.part (shore false) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,?_⟩
      intro equal
      obtain ⟨x,hx⟩ := meet
      have xt := (mem_cell _ _ _ _ _).mp hx
      have inside : x ∈ cell P Q (shore false) (shore j) :=
        equal ▸ (mem_part _ _ _).mpr xt.1
      have clash := ((mem_cell _ _ _ _ _).mp inside).2
      simp [xt.2] at clash
    exact (not_lt_of_ge bound) (Finset.card_lt_card strict)
  have weak (j : Bool) (pos : 0 < (cell P Q (shore true) (shore j)).card) :
      k ≤ (cell P Q (shore true) separator).card + (cell P Q separator separator).card +
        (cell P Q separator (shore j)).card := by
    rw [← cover_card]
    exact (lower true j (Finset.card_pos.mp pos)).trans
      (Finset.card_le_card (boundary_subset_cover P Q true j))
  have rs := row_card P Q separator
  have cs := column_card P Q separator
  have ra := row_card P Q (shore false)
  have cb := column_card P Q (shore false)
  have cd := column_card P Q (shore true)
  have sb := shoreSize false
  have sd := shoreSize true
  have ab := strong false
  have ad := strong true
  have cbound := weak false
  have dbound := weak true
  -- A nonempty atom corner forces the diagonally opposite corner empty.
  -- The size of the opposite Q-shore would then be less than the atom's.
  have emptyCorners (j : Bool) : (cell P Q (shore false) (shore j)).card = 0 := by
    cases j <;> omega
  constructor
  · intro x hx
    apply (mem_part _ _ _).mpr
    cases h : Q.region x with
    | separator => rfl
    | shore j =>
      have pos := Finset.card_pos.mpr (show (cell P Q (shore false) (shore j)).Nonempty from
        ⟨x,(mem_cell _ _ _ _ _).mpr ⟨(mem_part _ _ _).mp hx,h⟩⟩)
      have := emptyCorners j
      omega
  · have diff := Finset.card_sdiff_add_card_inter (Q.part separator) (P.part separator)
    rw [Finset.inter_comm] at diff
    change (Q.part separator \ P.part separator).card + (cell P Q separator separator).card =
      (Q.part separator).card at diff
    have h₁ := emptyCorners false
    have h₂ := emptyCorners true
    omega

/-- The five-cut application with both cuts supplied by their actual open
fragments. The family member can in particular be the endpoints of an edge. -/
theorem maderFiveAtom {A B S : Finset (Fin G.n)} (conn : KConnected 5 G)
    (atom : IsAtom G 5 F A) (cut : ProperFiveFragment G B)
    (member : S ∈ F) (inT : S ⊆ G.boundary B) (near : S ⊆ A ∪ G.boundary A)
    (meet : (A ∩ G.boundary B).Nonempty) :
    A ⊆ G.boundary B ∧ 2 * A.card ≤ (G.boundary B \ G.boundary A).card := by
  obtain ⟨P,left,ps,pn⟩ := SixConnectivity.realize A ⟨atom.nonempty,atom.order,atom.opposite⟩
  obtain ⟨Q,_,qs,qn⟩ := SixConnectivity.realize B cut
  change P.toCut.part (shore false) = A at left
  have h := maderAtom conn P.toCut Q.toCut (by rw [ps,atom.order])
    (by rw [qs,cut.2.1]) pn qn (left ▸ atom) member (qs ▸ inT)
    (by simpa only [left,ps] using near) (by simpa only [cell,left,qs] using meet)
  simpa only [left,qs,ps] using h

end C21.Graph.HelperAtom

#print axioms C21.Graph.HelperAtom.exists_atom
#print axioms C21.Graph.HelperAtom.maderAtom
#print axioms C21.Graph.HelperAtom.maderFiveAtom
