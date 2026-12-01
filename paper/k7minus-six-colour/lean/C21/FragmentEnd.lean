import C21.Reduction

/-! The five-cut end argument, including its local form when other five-cuts may
have singleton shores. The nine cells are intersections of actual vertex sets.
All bounds on their external neighbourhoods are deduced from adjacency. -/

namespace C21.Graph.FragmentEnd

inductive Region where
  | shore (right : Bool)
  | separator
  deriving DecidableEq

open Region

/-- The three labels partition all vertices. An edge cannot join opposite shores. -/
structure Cut (G : Graph) where
  region : Fin G.n → Region
  noCross : ∀ {x y i j}, region x = shore i → region y = shore j → G.graph.Adj x y → i = j

variable {G : Graph}

def Cut.part (P : Cut G) (i : Region) : Finset (Fin G.n) :=
  Finset.univ.filter (fun x => P.region x = i)

@[simp] private theorem mem_part (P : Cut G) (i : Region) (x : Fin G.n) :
    x ∈ P.part i ↔ P.region x = i := by simp [Cut.part]

private def cell (P Q : Cut G) (i j : Region) : Finset (Fin G.n) := P.part i ∩ Q.part j

@[simp] private theorem mem_cell (P Q : Cut G) (i j : Region) (x : Fin G.n) :
    x ∈ cell P Q i j ↔ P.region x = i ∧ Q.region x = j := by simp [cell]

private theorem part_disjoint (P : Cut G) {i j : Region} (h : i ≠ j) :
    Disjoint (P.part i) (P.part j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact h (((mem_part P i x).mp hx).symm.trans ((mem_part P j x).mp hy))

private theorem split_card (s : Finset (Fin G.n)) (Q : Cut G) :
    s.card = (s ∩ Q.part (shore false)).card + (s ∩ Q.part separator).card +
      (s ∩ Q.part (shore true)).card := by
  let a := s ∩ Q.part (shore false)
  let b := s ∩ Q.part separator
  let c := s ∩ Q.part (shore true)
  have cover : s = (a ∪ b) ∪ c := by
    ext x
    simp only [a,b,c, Finset.mem_union, Finset.mem_inter, mem_part]
    cases h : Q.region x with
    | separator => simp
    | shore side => cases side <;> simp
  have ab : Disjoint a b := (part_disjoint Q (by decide : shore false ≠ separator)).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have ac : Disjoint a c := (part_disjoint Q (by decide : shore false ≠ shore true)).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have bc : Disjoint b c := (part_disjoint Q (by decide : separator ≠ shore true)).mono
      Finset.inter_subset_right Finset.inter_subset_right
  calc
    s.card = ((a ∪ b) ∪ c).card := congrArg Finset.card cover
    _ = _ := by rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ac,bc⟩),
                     Finset.card_union_of_disjoint ab]

private theorem row_card (P Q : Cut G) (i : Region) :
    (P.part i).card = (cell P Q i (shore false)).card + (cell P Q i separator).card +
      (cell P Q i (shore true)).card := split_card _ _

private theorem column_card (P Q : Cut G) (j : Region) :
    (Q.part j).card = (cell P Q (shore false) j).card + (cell P Q separator j).card +
      (cell P Q (shore true) j).card := by
  simpa only [cell, Finset.inter_comm] using split_card (Q.part j) P

private def cornerCover (P Q : Cut G) (i j : Bool) : Finset (Fin G.n) :=
  (cell P Q (shore i) separator ∪ cell P Q separator separator) ∪ cell P Q separator (shore j)

private theorem cover_card (P Q : Cut G) (i j : Bool) :
    (cornerCover P Q i j).card = (cell P Q (shore i) separator).card +
      (cell P Q separator separator).card + (cell P Q separator (shore j)).card := by
  have disj₁ := part_disjoint P (by cases i <;> decide : shore i ≠ separator)
  have disj₂ := part_disjoint Q (by cases j <;> decide : separator ≠ shore j)
  unfold cornerCover cell
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · exact disj₁.mono Finset.inter_subset_left Finset.inter_subset_left
  · exact Finset.disjoint_union_left.mpr
      ⟨disj₁.mono Finset.inter_subset_left Finset.inter_subset_left,
       disj₂.mono Finset.inter_subset_right Finset.inter_subset_right⟩

/-- Any actual neighbour of the open corner outside it is in one of the
three cells adjoining it along the two separators. -/
private theorem boundary_subset_cover (P Q : Cut G) (i j : Bool) :
    G.boundary (cell P Q (shore i) (shore j)) ⊆ cornerCover P Q i j := by
  intro x hx
  obtain ⟨outside,a,ha,edge⟩ := (mem_vertexBoundary _ _ _).mp hx
  obtain ⟨hpa,hqa⟩ := (mem_cell _ _ _ _ _).mp ha
  have hp : P.region x = shore i ∨ P.region x = separator := by
    cases h : P.region x with
    | separator => exact Or.inr rfl
    | shore k => exact Or.inl (congrArg shore (P.noCross hpa h edge).symm)
  have hq : Q.region x = shore j ∨ Q.region x = separator := by
    cases h : Q.region x with
    | separator => exact Or.inr rfl
    | shore k => exact Or.inl (congrArg shore (Q.noCross hqa h edge).symm)
  simp only [mem_cell] at outside
  simp only [cornerCover, Finset.mem_union, mem_cell]
  tauto

private theorem separated_from_opposite (P Q : Cut G) (i j : Bool) :
    G.Separated (cell P Q (shore i) (shore j)) (P.part (shore (!i))) := by
  refine ⟨?_,?_⟩
  · exact (part_disjoint P (by cases i <;> decide : shore i ≠ shore (!i))).mono
      Finset.inter_subset_left (fun _ h => h)
  · intro a ha b hb e
    have bad := P.noCross ((mem_cell _ _ _ _ _).mp ha).1 ((mem_part _ _ _).mp hb) e
    cases i <;> contradiction

private theorem corner_lower (P Q : Cut G) (hc : KConnected 5 G) (i j : Bool)
    (ho : (P.part (shore (!i))).Nonempty) (hn : (cell P Q (shore i) (shore j)).Nonempty) :
    5 ≤ (cornerCover P Q i j).card :=
  (hc.2 _ _ hn ho (separated_from_opposite P Q i j)).trans
    (Finset.card_le_card (boundary_subset_cover P Q i j))

/-- Local five-cut end lemma. The first cut has open shores A and C, with A
labelled false. The second has two open shores and separator T. There cannot
be an edge xy of T with x in A and y in A or its separator, if no proper
smaller fragment of A has exactly five external neighbours including x and y.
The four lower bounds on the open shores are local to these two cuts. -/
theorem no_edge_through_end (G : Graph) (hc : KConnected 5 G) (P Q : Cut G)
    (ps : (P.part separator).card = 5) (qs : (Q.part separator).card = 5)
    (pbig : ∀ i, 4 ≤ (P.part (shore i)).card) (qbig : ∀ j, 4 ≤ (Q.part (shore j)).card)
    (x y : Fin G.n) (edge : G.graph.Adj x y)
    (px : P.region x = shore false) (py : P.region y = shore false ∨ P.region y = separator)
    (qx : Q.region x = separator) (qy : Q.region y = separator)
    (minimal : ∀ U : Finset (Fin G.n), U.Nonempty → U ⊂ P.part (shore false) →
      (∃ W : Finset (Fin G.n), W.Nonempty ∧ G.Separated U W) →
      (G.boundary U).card = 5 → x ∈ G.boundary U → y ∈ G.boundary U → False) : False := by
  classical
  have shore_ne (i : Bool) : (P.part (shore i)).Nonempty :=
    Finset.card_pos.mp (by have := pbig i; omega)
  have both_in (j : Bool) : x ∈ cornerCover P Q false j ∧ y ∈ cornerCover P Q false j := by
    simp only [cornerCover, Finset.mem_union, mem_cell]
    tauto
  have strong (j : Bool) (h : 0 < (cell P Q (shore false) (shore j)).card) :
      6 ≤ (cell P Q (shore false) separator).card + (cell P Q separator separator).card +
        (cell P Q separator (shore j)).card := by
    let U := cell P Q (shore false) (shore j)
    have hn : U.Nonempty := Finset.card_pos.mp h
    have sep : G.Separated U (P.part (shore true)) := separated_from_opposite P Q false j
    have lb := hc.2 _ _ hn (shore_ne true) sep
    change 5 ≤ (G.boundary (cell P Q (shore false) (shore j))).card at lb
    have sub := boundary_subset_cover P Q false j
    rw [← cover_card]
    by_contra fail
    have same := Finset.eq_of_subset_of_card_le sub (by omega)
    have bd : (G.boundary U).card = 5 := by
      change (G.boundary (cell P Q (shore false) (shore j))).card = 5
      have sameCard := congrArg Finset.card same
      omega
    have strict : U ⊂ P.part (shore false) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.inter_subset_left,?_⟩
      intro equal
      have xm : x ∈ U := equal.symm ▸ ((mem_part _ _ _).mpr px)
      have clash := ((mem_cell _ _ _ _ _).mp xm).2
      simp [qx] at clash
    exact minimal U hn strict ⟨_,shore_ne true,sep⟩ bd
      (same.symm ▸ (both_in j).1) (same.symm ▸ (both_in j).2)
  have weak (j : Bool) (h : 0 < (cell P Q (shore true) (shore j)).card) :
      5 ≤ (cell P Q (shore true) separator).card + (cell P Q separator separator).card +
        (cell P Q separator (shore j)).card := by
    rw [← cover_card]
    exact corner_lower P Q hc true j (shore_ne false) (Finset.card_pos.mp h)
  have ends : 2 ≤ (cell P Q (shore false) separator).card + (cell P Q separator separator).card := by
    have hxy : x ≠ y := edge.ne
    have inc : ({x,y} : Finset (Fin G.n)) ⊆
        cell P Q (shore false) separator ∪ cell P Q separator separator := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp only [Finset.mem_union, mem_cell] <;> tauto
    have h := Finset.card_le_card inc
    have disj : Disjoint (cell P Q (shore false) separator) (cell P Q separator separator) :=
      (part_disjoint P (by decide : shore false ≠ separator)).mono
        Finset.inter_subset_left Finset.inter_subset_left
    rw [Finset.card_union_of_disjoint disj] at h
    simpa [hxy] using h
  have rs := row_card P Q separator
  have cs := column_card P Q separator
  have ra := row_card P Q (shore false)
  have rc := row_card P Q (shore true)
  have cb := column_card P Q (shore false)
  have cd := column_card P Q (shore true)
  have leftSize := pbig false
  have rightSize := pbig true
  have lowerSize := qbig false
  have upperSize := qbig true
  have ab := strong false
  have ad := strong true
  have cbound := weak false
  have dbound := weak true
  omega

/-- A proper fragment has five external neighbours and a nonempty opposite side. -/
def ProperFiveFragment (G : Graph) (A : Finset (Fin G.n)) : Prop :=
  A.Nonempty ∧ (G.boundary A).card = 5 ∧
    ∃ W : Finset (Fin G.n), W.Nonempty ∧ G.Separated A W

/-- The boundary of this fragment contains an actual edge of the given family. -/
def FamilyFragment (G : Graph) (F : Set (Sym2 (Fin G.n))) (A : Finset (Fin G.n)) : Prop :=
  ProperFiveFragment G A ∧ ∃ x ∈ G.boundary A, ∃ y ∈ G.boundary A, G.graph.Adj x y ∧ s(x,y) ∈ F

def IsFamilyEnd (G : Graph) (F : Set (Sym2 (Fin G.n))) (A : Finset (Fin G.n)) : Prop :=
  FamilyFragment G F A ∧ ∀ U, U ⊂ A → ¬FamilyFragment G F U

private theorem cut_shore_fragment (hc : KConnected 5 G) (P : Cut G)
    (hk : (P.part separator).card = 5) (hn : ∀ i, (P.part (shore i)).Nonempty) (i : Bool) :
    ProperFiveFragment G (P.part (shore i)) := by
  have separated : G.Separated (P.part (shore i)) (P.part (shore (!i))) := by
    refine ⟨part_disjoint P (by cases i <;> decide), ?_⟩
    intro a ha b hb edge
    have clash := P.noCross ((mem_part _ _ _).mp ha) ((mem_part _ _ _).mp hb) edge
    cases i <;> contradiction
  have inc : G.boundary (P.part (shore i)) ⊆ P.part separator := by
    intro x hx
    obtain ⟨outside,a,ha,edge⟩ := (mem_vertexBoundary _ _ _).mp hx
    apply (mem_part _ _ _).mpr
    cases h : P.region x with
    | separator => rfl
    | shore j =>
      have eq := P.noCross ((mem_part _ _ _).mp ha) h edge
      exact (outside ((mem_part _ _ _).mpr (h.trans (congrArg shore eq.symm)))).elim
  have lo := hc.2 _ _ (hn i) (hn (!i)) separated
  have hi := Finset.card_le_card inc
  exact ⟨hn i, by omega, _, hn (!i), separated⟩

/-- The family's end lemma with the original uniform hypothesis on proper
five-fragment sizes. The same selected edge witnesses the forbidden smaller
family fragment if the relevant corner neighbourhood has order five. -/
theorem no_family_edge_through_end (G : Graph) (hc : KConnected 5 G)
    (large : ∀ A, ProperFiveFragment G A → 4 ≤ A.card) (F : Set (Sym2 (Fin G.n)))
    (P Q : Cut G) (ps : (P.part separator).card = 5) (qs : (Q.part separator).card = 5)
    (pn : ∀ i, (P.part (shore i)).Nonempty) (qn : ∀ j, (Q.part (shore j)).Nonempty)
    (hend : IsFamilyEnd G F (P.part (shore false))) (x y : Fin G.n)
    (edge : G.graph.Adj x y) (hF : s(x,y) ∈ F) (px : P.region x = shore false)
    (py : P.region y = shore false ∨ P.region y = separator)
    (qx : Q.region x = separator) (qy : Q.region y = separator) : False := by
  apply no_edge_through_end G hc P Q ps qs
    (fun i => large _ (cut_shore_fragment hc P ps pn i))
    (fun j => large _ (cut_shore_fragment hc Q qs qn j)) x y edge px py qx qy
  intro U hu strict proper five hx hy
  exact hend.2 U strict ⟨⟨hu, five, proper⟩, x, hx, y, hy, edge, hF⟩

end C21.Graph.FragmentEnd
