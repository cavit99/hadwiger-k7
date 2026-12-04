module

public import Paper2.HighTangle.CleanDiscSubdivision

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph

variable {U V : Type} [LinearOrder U] {H : SimpleGraph U} {G : SimpleGraph V}

theorem TemplateSubdivision.liftWalk_append (S : TemplateSubdivision H G) {x y z : U}
    (P : H.Walk x y) (Q : H.Walk y z) :
    S.liftWalk (P.append Q) = (S.liftWalk P).append (S.liftWalk Q) := by
  induction P with
  | nil => rfl
  | cons _ _ ih => simp only [Walk.cons_append, liftWalk, ih, Walk.append_assoc]

/-- The position of an original vertex in the subdivision walk is the
total length of the edges expanded before that vertex. -/
theorem TemplateSubdivision.getVert_liftWalk (S : TemplateSubdivision H G)
    {x y : U} (P : H.Walk x y) (i : ℕ) :
    (S.liftWalk P).getVert (S.liftWalk (P.take i)).length = S.vertex (P.getVert i) := by
  have h := congrArg S.liftWalk (P.append_take_drop_eq i)
  rw [S.liftWalk_append] at h
  rw [← h, Walk.getVert_append', ite_eq_left le_rfl, Walk.getVert_length]

/-- These positions increase strictly through the template walk, so cyclic
alternation of selected feet survives subdivision. -/
theorem TemplateSubdivision.liftWalk_prefix_strict (S : TemplateSubdivision H G)
    {x y : U} (P : H.Walk x y) {i j : ℕ} (hij : i < j) (hj : j ≤ P.length) :
    (S.liftWalk (P.take i)).length < (S.liftWalk (P.take j)).length := by
  induction P generalizing i j with
  | nil => simp at hj; omega
  | cons h tail ih =>
    cases j with
    | zero => omega
    | succ j =>
      have hj' : j ≤ tail.length := by rw [Walk.length_cons] at hj; omega
      cases i with
      | zero =>
        have hpos : 0 < (S.replacement h).length := by
          by_contra hn
          have he : (S.replacement h).length = 0 := by omega
          have hf := (S.replacement h).getVert_length
          rw [he, Walk.getVert_zero] at hf
          exact h.ne (S.vertex.injective hf)
        change 0 < ((S.replacement h).append (S.liftWalk (tail.take j))).length
        rw [Walk.length_append]
        exact hpos.trans_le (Nat.le_add_right ..)
      | succ i =>
        have hlt := ih (i := i) (j := j) (by omega) hj'
        change ((S.replacement h).append (S.liftWalk (tail.take i))).length <
          ((S.replacement h).append (S.liftWalk (tail.take j))).length
        rw [Walk.length_append, Walk.length_append]
        exact Nat.add_lt_add_left hlt _

/-- Proper vertex positions of a template cycle remain proper positions of
the lifted cycle, including the initial position. -/
theorem TemplateSubdivision.liftWalk_prefix_lt_length (S : TemplateSubdivision H G)
    {x y : U} (P : H.Walk x y) {i : ℕ} (hi : i < P.length) :
    (S.liftWalk (P.take i)).length < (S.liftWalk P).length := by
  have hm := S.liftWalk_prefix_strict P hi le_rfl
  have hs := congrArg S.liftWalk (P.append_take_drop_eq P.length)
  rw [S.liftWalk_append] at hs
  exact hm.trans_le (by rw [← hs, Walk.length_append]; exact Nat.le_add_right ..)

end Paper2.HighTangle
