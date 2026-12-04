module

public import Paper2.HighTangle.ReceiverManyShells
public import Paper2.HighTangle.ReceiverManyCopies
public import Paper2.HighTangle.ReceiverVerticalMatching

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.GM16 GraphMinor.HP25

variable {n q : ℕ} {I U : Type}

/-- The collar of the common wall has one inward leaf at each
of the gateways of each hole. -/
def receiverManyCollar (hole : I → WallRectangle n) (column : I → Fin q ↪ ℕ)
    (left : ∀ i j, (hole i).left + 1 < column i j) (right : ∀ i j, column i j < (hole i).right)
    (sep : Pairwise fun i j => (hole i).right < (hole j).left ∨ (hole j).right < (hole i).left) :
    SimpleGraph (↥(receiverMultiOutside hole) ⊕ (I × Fin q)) :=
  receiverMatchedSum (receiverMultiShell hole) ⊥
    (receiverMultiGateway hole column left right sep) (Equiv.refl _).toEmbedding

def receiverManyLeaf (hole : I → WallRectangle n) (q : ℕ) :
    I × Fin q ↪ (↥(receiverMultiOutside hole) ⊕ (I × Fin q)) :=
  ⟨Sum.inr, Sum.inr_injective⟩

def receiverManySlot (I : Type) (slot : Fin q ↪ U) : I × Fin q ↪ I × U :=
  ⟨fun t => (t.1, slot t.2), fun i j h => by
    have h₁ : i.1 = j.1 := congrArg (Prod.fst : I × U → I) h
    have h₂ : slot i.2 = slot j.2 := congrArg (Prod.snd : I × U → U) h
    exact Prod.ext h₁ (slot.injective h₂)⟩

/-- Draw all catalogue copies at once in the same wall, with every
gateway joined to its prescribed slot by its own inward leaf. -/
theorem receiver_many_shell_placement [Finite I] [Finite U]
    (hole : I → WallRectangle n) (column : I → Fin q ↪ ℕ)
    (left : ∀ i j, (hole i).left + 1 < column i j) (right : ∀ i j, column i j < (hole i).right)
    (sep : Pairwise fun i j => (hole i).right < (hole j).left ∨ (hole j).right < (hole i).left)
    {K : SimpleGraph U} (catalogue : I → PlaneEmbedding K univ) (slot : Fin q ↪ U)
    (below : ∀ i z, z ∈ (catalogue i).U → z ∈ (hole i).holePlane ∧ z.im ≤ ((hole i).top.val : ℝ) - 1 / 2)
    (atSlot : ∀ i j, (catalogue i).pt (slot j) = ⟨column i j, ((hole i).top.val : ℝ) - 1 / 2⟩) :
    ∃ D : PlaneEmbedding (receiverMatchedSum (receiverManyCollar hole column left right sep)
        (receiverCopiesGraph I K) (receiverManyLeaf hole q) (receiverManySlot I slot)) univ,
      (∀ v, D.pt (Sum.inl (Sum.inl v)) = receiverComplexCoordinates (rectangularGridPoint v.val)) ∧
      (∀ i v, D.pt (Sum.inr (i, v)) = (catalogue i).pt v) ∧
      (∀ u v, (receiverMultiShell hole).Adj u v →
        D.line (Sum.inl (Sum.inl u)) (Sum.inl (Sum.inl v)) =
          receiverComplexCoordinates '' rectangularGridLine s(u.val, v.val)) := by
  obtain ⟨d, hP, hL, wallAvoid⟩ := receiverMultiShell_drawing hole
  have rsep {i j : I} (h : i ≠ j) :
      ((hole i).right : ℝ) < (hole j).left ∨ ((hole j).right : ℝ) < (hole i).left := by
    rcases sep h with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  have apart : Pairwise fun i j => Disjoint (catalogue i).U (catalogue j).U := by
    intro i j hij
    refine disjoint_left.2 ?_
    intro z hi hj
    have hi' := ((hole i).holePlane_coordinates z).1 (below i z hi).1
    have hj' := ((hole j).holePlane_coordinates z).1 (below j z hj).1
    rcases rsep hij with h | h
    · linarith [hi'.1.2, hj'.1.1]
    · linarith [hj'.1.2, hi'.1.1]
  obtain ⟨k, cP, _, cU⟩ := receiverCopies_drawing catalogue apart
  let gate := receiverMultiGateway hole column left right sep
  let s := receiverManySlot I slot
  let t (i : I × Fin q) : ℝ := (hole i.1).top.val
  let x : (I × Fin q) ↪ ℝ := ⟨fun i => column i.1 i.2, fun i j he => by
    change (column i.1 i.2 : ℝ) = (column j.1 j.2 : ℝ) at he
    have eq : column i.1 i.2 = column j.1 j.2 := by exact_mod_cast he
    exact receiverMulti_column_injective hole column left right sep eq⟩
  have pLeft (i : I × Fin q) : d.pt (gate i) = ⟨x i, t i⟩ := by
    rw [hP]
    exact Complex.ext rfl rfl
  have pRight (i : I × Fin q) : k.pt (s i) = ⟨x i, t i - 1 / 2⟩ :=
    (cP i.1 (slot i.2)).trans (atSlot i.1 i.2)
  have dApart : Disjoint d.U k.U := by
    refine disjoint_left.2 ?_
    intro z hz hk
    obtain ⟨i, hi⟩ := mem_iUnion.1 (cU hk)
    exact disjoint_left.1 (wallAvoid i) hz (below i z hi).1
  have bound (i : I × Fin q) : ((hole i.1).left : ℝ) + 1 < x i ∧ x i < (hole i.1).right := by
    change ((hole i.1).left : ℝ) + 1 < (column i.1 i.2 : ℝ) ∧
      (column i.1 i.2 : ℝ) < ((hole i.1).right : ℝ)
    exact ⟨by exact_mod_cast left i.1 i.2, by exact_mod_cast right i.1 i.2⟩
  have clearLeft (i : I × Fin q) (z : ℂ) (he : z.re = x i)
      (lo : t i - 1 / 2 ≤ z.im) (hi : z.im < t i) : z ∉ d.U := by
    intro hz
    have hb : ((hole i.1).bottom.val : ℝ) + 1 < t i := by
      change ((hole i.1).bottom.val : ℝ) + 1 < ((hole i.1).top.val : ℝ)
      exact_mod_cast (hole i.1).inside_height
    have hz' : z ∈ (hole i.1).holePlane := ((hole i.1).holePlane_coordinates z).2
      ⟨by rw [he]; exact bound i, by linarith, hi⟩
    exact disjoint_left.1 (wallAvoid i.1) hz hz'
  have clearRight (i : I × Fin q) (z : ℂ) (he : z.re = x i)
      (lo : t i - 1 / 2 < z.im) (_hi : z.im ≤ t i) : z ∉ k.U := by
    intro hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 (cU hz)
    by_cases eq : i.1 = j
    · subst j
      exact lo.not_ge (below i.1 z hj).2
    · have hx := ((hole j).holePlane_coordinates z).1 (below j z hj).1
      rw [he] at hx
      rcases rsep eq with h | h
      · linarith [(bound i).2, hx.1.1]
      · linarith [(bound i).1, hx.1.2]
  obtain ⟨D, dp, kp, dl, _⟩ :=
    receiver_vertical_matching_drawing d k gate s x t dApart pLeft pRight clearLeft clearRight
  exact ⟨D, fun v => (dp v).trans (hP v), fun i v => (kp (i, v)).trans (cP i v),
    fun u v e => (dl u v).trans (hL u v e)⟩

end Paper2.HighTangle
