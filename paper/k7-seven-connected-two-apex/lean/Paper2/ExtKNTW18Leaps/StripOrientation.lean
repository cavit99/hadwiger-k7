module

public import Paper2.ExtKNTW18Leaps.RegionLocalization
import Mathlib.Data.Fin.Rev
import GraphMinor.GM09.Section10e

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set List Graph GraphMinor.GM09 GraphMinor.Surface Paper2.ExtKNTW18

variable {V E : Type} {G : Graph V E} {A B : Set V} {n : ℕ}

/-- List a spoke in the direction induced by an incident strip. -/
def stripSpoke (R : OrderedLinkage G A B n) (i : Fin (n + 1)) (j : Fin n)
    : Fin (R.length j + 1) → V :=
  if i = j.castSucc then R.vertex j else R.vertex j ∘ Fin.rev

theorem stripSpoke.range (R : OrderedLinkage G A B n) (i : Fin (n + 1)) (j : Fin n) :
    Set.range (stripSpoke R i j) = Set.range (R.vertex j) := by
  ext x
  by_cases h : i = j.castSucc
  · simp [stripSpoke,h]
  · simp only [stripSpoke,h,ite_false,Set.mem_range]
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t.rev,rfl⟩
    · rintro ⟨t,rfl⟩
      exact ⟨t.rev,by simp only [Function.comp_apply,Fin.rev_rev]⟩

theorem stripSpoke.injective (R : OrderedLinkage G A B n) (i : Fin (n + 1)) (j : Fin n)
    (h : Function.Injective (R.vertex j)) : Function.Injective (stripSpoke R i j) := by
  by_cases hi : i = j.castSucc
  · simpa [stripSpoke, hi] using h
  · simpa [stripSpoke, hi] using h.comp Fin.rev_injective

theorem stripSpoke.adjacent_indices (R : OrderedLinkage G A B n) (i : Fin (n + 1)) (j : Fin n)
    (h : ∀ p q, G.Adj (R.vertex j p) (R.vertex j q) →
      p.val ≤ q.val + 1 ∧ q.val ≤ p.val + 1)
    {p q : Fin (R.length j + 1)} (ha : G.Adj (stripSpoke R i j p) (stripSpoke R i j q)) :
    p.val ≤ q.val + 1 ∧ q.val ≤ p.val + 1 := by
  by_cases hi : i = j.castSucc
  · exact h p q (by simpa only [stripSpoke, hi, ite_eq_left] using ha)
  · have ⟨hp,hq⟩ := h p.rev q.rev (by simpa only [stripSpoke, hi, ite_false,Function.comp_apply] using ha)
    simp only [Fin.val_rev] at hp hq
    have hp' := p.isLt
    have hq' := q.isLt
    omega

theorem stripSpoke.bar_at_ends {S : Society V E} (R : OrderedLinkage S.G A B n)
    (hbar : A ∪ B = S.Ω.bar) (i : Fin (n + 1)) (j : Fin n)
    (p : Fin (R.length j + 1)) (hp : stripSpoke R i j p ∈ S.Ω.bar) :
    p.val = 0 ∨ p.val + 1 = R.length j + 1 := by
  have base (t : Fin (R.length j + 1)) (ht : R.vertex j t ∈ S.Ω.bar) :
      t = 0 ∨ t = Fin.last (R.length j) :=
    (show R.vertex j t ∈ A ∪ B from hbar.symm ▸ ht).imp (R.mem_source j t).mp (R.mem_target j t).mp
  by_cases hi : i = j.castSucc
  · rcases base p (by simpa only [stripSpoke, hi, ite_eq_left] using hp) with rfl | rfl <;> simp
  · rcases base p.rev (by simpa only [stripSpoke, hi, ite_false,Function.comp_apply] using hp) with h | h
    · exact Or.inr (by rw [← Fin.rev_rev p,h]; simp)
    · exact Or.inl (by rw [← Fin.rev_rev p,h]; simp)

private theorem ofFn_rev {m : ℕ} (f : Fin m → V) :
    List.ofFn (fun t => f t.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_reverse]
  intro i hi hi'
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev, List.length_ofFn]
  omega

/-- The strip-oriented enumeration agrees with the traversal used
in the strip orbit. -/
theorem stripSpoke.support {S : Society V E} (R : OrderedLinkage S.G A B n)
    {P : Fin n → Graph V E} {u v : Fin n → V} (hp : ∀ j, IsBump S (P j) (u j) (v j))
    (hlist : ∀ j, (pathWalkTS (hp j).1.1.symm).support = List.ofFn (R.vertex j))
    (i : Fin (n + 1)) (j : Fin n) :
    List.ofFn (stripSpoke R i j) =
      if i = j.castSucc then (pathWalkTS (hp j).1.1.symm).support else (pathWalkTS (hp j).1.1).support := by
  by_cases hi : i = j.castSucc
  · simp only [stripSpoke, hi, ite_eq_left, hlist]
  · simp only [stripSpoke, hi, ite_false]
    change List.ofFn (fun t => R.vertex j t.rev) = _
    rw [ofFn_rev, ← hlist j]
    exact (support_pathWalkTS_symm (hp j).1.1.symm).symm

/-- Any chosen bordering spoke can be moved to the first block of the
strip orbit by a cyclic shift. -/
theorem exists_spoke_first_strip_orbit {S : Society V E} {Ω : CyclicPerm V}
    (R : OrderedLinkage S.G A B n)
    {P : Fin n → Graph V E} {u v : Fin n → V} (hp : ∀ j, IsBump S (P j) (u j) (v j))
    (hlist : ∀ j, (pathWalkTS (hp j).1.1.symm).support = List.ofFn (R.vertex j))
    {i : Fin (n + 1)} {j : Fin n} (hOrbit : Ω.IsOrbitList (stripOrbit hp i))
    (hi : i = j.castSucc ∨ i = j.succ) :
    ∃ rest : List V, Ω.IsOrbitList (List.ofFn (stripSpoke R i j) ++ rest) ∧
      {x | x ∈ List.ofFn (stripSpoke R i j) ++ rest} = {x | x ∈ stripOrbit hp i} := by
  have hn : n ≠ 0 := Nat.ne_zero_of_lt j.isLt
  have hn' : j.succ ≠ j.castSucc := fun e => by
    have h : j.val + 1 = j.val := congrArg Fin.val e
    omega
  have hS := stripSpoke.support R hp hlist i j
  suffices ∃ rest : List V, Ω.IsOrbitList (List.ofFn (stripSpoke R i j) ++ rest) by
    obtain ⟨rest,hR⟩ := this
    exact ⟨rest,hR,hR.2.2.1.trans hOrbit.2.2.1.symm⟩
  rcases hi with h | h
  · have hIn : i.val ≠ n := by
      have hj := j.isLt
      have h' : i.val = j.val := congrArg Fin.val h
      omega
    rw [ite_eq_left h] at hS
    by_cases hOut : i.val = 0
    · have e : (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) = j := by
        apply Fin.ext
        exact hOut.symm.trans (congrArg Fin.val h)
      rw [stripOrbit, dite_eq_right hn, dite_eq_left hOut, stripOrbitOuter, e, ← hS] at hOrbit
      exact ⟨_,hOrbit⟩
    · have hval : i.val = j.val := congrArg Fin.val h
      have e : (⟨i.val, by have := i.isLt; omega⟩ : Fin n) = j := Fin.ext hval
      rw [stripOrbit, dite_eq_right hn, dite_eq_right hOut, dite_eq_right hIn,
        stripOrbitBetween,e,← hS] at hOrbit
      exact ⟨_,by simpa only [List.append_assoc] using hOrbit⟩
  · have hOut : i.val ≠ 0 := by
      have h' : i.val = j.val + 1 := congrArg Fin.val h
      omega
    have hi' : i ≠ j.castSucc := fun e => hn' (h.symm.trans e)
    rw [ite_eq_right hi'] at hS
    by_cases hIn : i.val = n
    · have e : (⟨n - 1, by omega⟩ : Fin n) = j := by
        apply Fin.ext
        have h' : i.val = j.val + 1 := congrArg Fin.val h
        change n - 1 = j.val
        omega
      rw [stripOrbit,dite_eq_right hn,dite_eq_right hOut,dite_eq_left hIn,stripOrbitInner,e,← hS] at hOrbit
      exact ⟨_,hOrbit⟩
    · have e : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin n) = j := by
        apply Fin.ext
        have h' : i.val = j.val + 1 := congrArg Fin.val h
        change i.val - 1 = j.val
        omega
      rw [stripOrbit,dite_eq_right hn,dite_eq_right hOut,dite_eq_right hIn,stripOrbitBetween,e,← hS] at hOrbit
      let k : Fin n := ⟨i.val, by have := i.isLt; omega⟩
      let W := (pathWalkTS (hp k).1.1.symm).support ++
        S.Ω.intervalList (hp k).1.2.2.2 (hp j).1.2.2.2
      let I := S.Ω.intervalList (hp j).1.2.2.1 (hp k).1.2.2.1
      have hO : Ω.IsOrbitList (W ++ (List.ofFn (stripSpoke R i j) ++ I)) := by
        simpa only [List.append_assoc, W, I, k] using hOrbit
      exact ⟨I ++ W,by simpa only [List.append_assoc] using orbit_append_comm hO⟩

/-- Reindex a rim cross by another orbit of the same cyclic
permutation, preserving its two graphs and its four ends. -/
theorem RimCross.reorient {Ω : CyclicPerm V} {L M : List V} (C : RimCross G L)
    (hL : Ω.IsOrbitList L) (hM : Ω.IsOrbitList M) :
    ∃ D : RimCross G M, [D.a,D.b,D.c,D.d].Perm [C.a,C.b,C.c,C.d] ∧
      ((D.P = C.P ∧ D.Q = C.Q) ∨ (D.P = C.Q ∧ D.Q = C.P)) := by
  exact RimCross.of_crossing_paths_in_orbit hM C.pathP C.pathQ
    (hL.2.2.1 ▸ C.cleanP) (hL.2.2.1 ▸ C.cleanQ) C.disjoint
    (Or.inl ((orbit_clockwise hL).sublist C.ordered))

end Paper2.ExtKNTW18Leaps
