import SevenColour.SectionThree
import SevenColour.Nine

namespace SevenColour
open C21 C21.Graph C21.Graph.RootedSeparation Finset

abbrev Pair (G : Graph) := Fin G.n × Fin G.n

def Apart {G : Graph} (e f : Pair G) :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

def Across (G : Graph) (x y a b : Fin G.n) :=
  G.graph.Adj x a ∧ G.graph.Adj y b ∧ ¬ G.graph.Adj x b ∧ ¬ G.graph.Adj y a

def Opposite (G : Graph) (e f : Pair G) :=
  Apart (G := G) e f ∧ G.graph.Adj e.1 e.2 ∧ G.graph.Adj f.1 f.2 ∧
  (Across G e.1 e.2 f.1 f.2 ∨ Across G e.1 e.2 f.2 f.1)

def DisjointPairs (G : Graph) (M : Finset (Pair G)) :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Apart (G := G) e f

/-- The two structural consequences used in the cycle estimate. -/
def OpponentBound (G : Graph) : Prop :=
  (∀ e : Pair G, Low G e.1 e.2 → ∀ T : Finset (Pair G),
    DisjointPairs G T → (∀ f ∈ T, Opposite G e f) → T.card ≤ 2)

def SquareBounds (G : Graph) : Prop := OpponentBound G ∧
  (∀ x y a b c : Fin G.n, a ≠ c → x ≠ b → y ≠ a → y ≠ c → G.graph.Adj x y →
    G.graph.Adj a b → G.graph.Adj c b → Across G x y a b → Across G x y c b →
      G.trianglesOn y b ≤ 2)

noncomputable def conflicts (G : Graph) (M : Finset (Pair G)) := by
  classical exact ((M ×ˢ M).filter (fun ef => Opposite G ef.1 ef.2)).card

/-- Count ordered pairs. Drop the helpful K₄ term from the exact identity. -/
def MatchingBudget (G : Graph) (p : ℕ) : Prop :=
  ∀ M : Finset (Pair G), DisjointPairs G M → (∀ e ∈ M, Low G e.1 e.2) →
    4 * M.card ≤ 2 * p + conflicts G M


theorem square_bounds (mc : MaderConnectivity) (me : MaderEdgeBound)
    (rst : RSTDegrees) (dv : RootedTargets) (G : Graph) (free : ¬IsMinor K7 G.graph)
    (crit : CriticalAt 7 G) (opp : OpponentBound G) : SquareBounds G := by
  refine ⟨opp,?_⟩
  rintro x y a b c ac xb ya yc xy ab cb ⟨xa,yb,nxb,nya⟩ ⟨xc,_,_,nyc⟩
  have bound := section_three mc me rst dv G free crit y b x yb xy.symm xb.symm
  let S := (G.neighbours b ∩ (G.neighbours y ∪ G.neighbours x)) \ {y,b,x}
  have sub : insert a (insert c (common G y b)) ⊆ S := by
    intro v hv
    rcases mem_insert.mp hv with rfl | k
    · exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_neighbours _ _ _).mpr ab.symm,
        mem_union_right _ ((mem_neighbours _ _ _).mpr xa)⟩,
        by simp [ya.symm,ab.ne,xa.ne.symm]⟩
    rcases mem_insert.mp k with rfl | m
    · exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_neighbours _ _ _).mpr cb.symm,
        mem_union_right _ ((mem_neighbours _ _ _).mpr xc)⟩,
        by simp [yc.symm,cb.ne,xc.ne.symm]⟩
    obtain ⟨vy,vb⟩ := mem_inter.mp m
    have bv := (mem_neighbours _ _ _).mp vb
    have yv := (mem_neighbours _ _ _).mp vy
    have vx : v ≠ x := fun e => nxb (e ▸ bv.symm)
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨vb,mem_union_left _ vy⟩,by simp [yv.ne.symm,bv.ne.symm,vx]⟩
  have small := (card_le_card sub).trans bound
  have ao : a ∉ common G y b := fun m => nya ((mem_neighbours _ _ _).mp (mem_inter.mp m).1)
  have co : c ∉ common G y b := fun m => nyc ((mem_neighbours _ _ _).mp (mem_inter.mp m).1)
  rw [card_insert_of_not_mem (by simp [ac,ao]),card_insert_of_not_mem co] at small
  rw [triangles]
  omega

#print axioms square_bounds
end SevenColour
