import SevenColour.SectionTwo
import SevenColour.Nine

/-! Section 1. Cover all five-cliques by two sets of size at most six.
We need no classification of the cliques within either set. -/
namespace SevenColour
open C21 C21.Graph EndCount Finset

def Five (G : Graph) (A : Finset (Fin G.n)) : Prop :=
  A.card = 5 ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.graph.Adj x y

/-- Kawarabayashi and Toft as stated in Rolek–Song–Thomas, Theorem 1.5. -/
def ThreeCliques : Prop :=
  ∀ G : Graph, KConnected 7 G → 19 ≤ G.n →
    ∀ A B C, Five G A → Five G B → Five G C → 12 ≤ (A ∪ B ∪ C).card →
      IsMinor K7 G.graph

variable {G : Graph} {A B C : Finset (Fin G.n)}

private theorem Five.pair_sub (h : Five G A) {x y} (a : x ∈ A) (b : y ∈ A) :
    A ⊆ insert x (insert y (common G x y)) := by
  intro v m
  by_cases vx : v = x
  · exact mem_insert.mpr (Or.inl vx)
  by_cases vy : v = y
  · exact mem_insert_of_mem (mem_insert.mpr (Or.inl vy))
  exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr
    ⟨(mem_neighbours _ _ _).mpr (h.2 x a v m (Ne.symm vx)),
     (mem_neighbours _ _ _).mpr (h.2 y b v m (Ne.symm vy))⟩))

private theorem pair_cover (facts : LocalBounds G) (a : Five G A) (b : Five G B)
    (c : Five G C) (many : 2 ≤ (A ∩ B ∩ C).card) : (A ∪ B ∪ C).card ≤ 6 := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp many
  obtain ⟨xa,xb⟩ := mem_inter.mp (mem_inter.mp hx).1
  obtain ⟨ya,yb⟩ := mem_inter.mp (mem_inter.mp hy).1
  have sub := union_subset (union_subset (a.pair_sub xa ya) (b.pair_sub xb yb))
    (c.pair_sub (mem_inter.mp hx).2 (mem_inter.mp hy).2)
  have small : (common G x y).card ≤ 4 := facts.codegree x y (a.2 x xa y ya ne)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right small 1)) 1))

private theorem close_pair (facts : LocalBounds G) (a : Five G A) (b : Five G B)
    (many : 2 ≤ (A ∩ B).card) : (A ∪ B).card ≤ 6 ∧ 4 ≤ (A ∩ B).card := by
  have bound := pair_cover facts a a b (by rwa [inter_self])
  rw [union_self] at bound
  have count := card_union_add_card_inter A B
  rw [a.1,b.1] at count
  exact ⟨bound,by omega⟩

/-- All five-cliques sharing a pair with A fit into one set of six.
Any two of them already share two vertices inside A. -/
theorem Five.cluster (a : Five G A) (facts : LocalBounds G) :
    ∃ U : Finset (Fin G.n), U.card ≤ 6 ∧
      ∀ C, Five G C → 2 ≤ (A ∩ C).card → C ⊆ U := by
  by_cases ex : ∃ B, Five G B ∧ 2 ≤ (A ∩ B).card ∧ ¬ B ⊆ A
  · obtain ⟨B,b,many,more⟩ := ex
    obtain ⟨le,ab⟩ := close_pair facts a b many
    have big : 5 < (A ∪ B).card := by
      rw [← a.1]
      exact card_lt_card ⟨subset_union_left,fun sub => more (subset_union_right.trans sub)⟩
    refine ⟨A ∪ B,le,?_⟩
    intro C c near
    have ac := (close_pair facts a c near).2
    have sum := card_union_add_card_inter (A ∩ B) (A ∩ C)
    have atMost := card_le_card (union_subset (inter_subset_left (s₁ := A) (s₂ := B))
      (inter_subset_left (s₁ := A) (s₂ := C)))
    have eq : (A ∩ B) ∩ (A ∩ C) = A ∩ B ∩ C := by ext; simp; tauto
    rw [eq] at sum
    rw [a.1] at atMost
    have total := pair_cover facts a b c (by omega)
    have same := eq_of_subset_of_card_le (show A ∪ B ⊆ A ∪ B ∪ C from subset_union_left)
      (by omega)
    exact subset_union_right.trans (le_of_eq same.symm)
  refine ⟨A,a.1.le.trans (by decide),?_⟩
  intro C c near
  exact Classical.byContradiction fun outside => ex ⟨C,c,near,outside⟩

#print axioms Five.cluster

theorem cover_fives (kt : ThreeCliques) (facts : SevenCutFacts G) (free : ¬ IsMinor K7 G.graph) :
    ∃ U : Finset (Fin G.n), U.card ≤ 12 ∧ ∀ x, InFive G x → x ∈ U := by
  by_cases ex : ∃ A, Five G A
  · obtain ⟨A,a⟩ := ex
    obtain ⟨U,su,cu⟩ := a.cluster facts.localBounds
    by_cases next : ∃ B, Five G B ∧ ¬ B ⊆ U
    · obtain ⟨B,b,more⟩ := next
      obtain ⟨V,sv,cv⟩ := b.cluster facts.localBounds
      refine ⟨U ∪ V,(card_union_le _ _).trans (by omega),?_⟩
      rintro x ⟨C,s,xm,cl⟩
      have c : Five G C := ⟨s,cl⟩
      by_contra out
      have ab : (A ∩ B).card < 2 := lt_of_not_ge fun h => more (cu _ b h)
      have ac : (A ∩ C).card < 2 := lt_of_not_ge fun h => out (mem_union_left _ (cu _ c h xm))
      have bc : (B ∩ C).card < 2 := lt_of_not_ge fun h => out (mem_union_right _ (cv _ c h xm))
      apply free
      apply kt G facts.conn ((by decide : 19 ≤ 29).trans facts.order) A B C a b c
      have sum := card_union_add_card_inter A B
      have tot := card_union_add_card_inter (A ∪ B) C
      rw [a.1,b.1] at sum
      rw [union_inter_distrib_right] at tot
      have small := card_union_le (A ∩ C) (B ∩ C)
      omega
    refine ⟨U,by omega,?_⟩
    rintro x ⟨B,s,xm,cl⟩
    exact Classical.byContradiction fun out => next ⟨B,⟨s,cl⟩,fun sub => out (sub xm)⟩
  refine ⟨∅,by simp,?_⟩
  rintro x ⟨A,s,_,cl⟩
  exact (ex ⟨A,s,cl⟩).elim

#print axioms cover_fives
end SevenColour
