module

public import Paper2.ExtHT2018.TriangleRim
import GraphMinor.HP25.CrossTools

/-! Free crossings are independent of the first entry of a cyclic rim. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set GraphMinor

variable {V : Type} {G : SimpleGraph V}

/-- The first pair and second pair are the two crossing legs. Each leg
uses at least two segments and each segment has a foot outside the other two. -/
def FreeCrossFeet (segment : Fin 3 → Set V) (a b c d : V) : Prop :=
  (∀ i, ¬ (a ∈ segment i ∧ b ∈ segment i) ∧ ¬ (c ∈ segment i ∧ d ∈ segment i)) ∧
  ∀ i, ∃ x ∈ ({a,b,c,d} : Set V), ∀ j ≠ i, x ∉ segment j

/-- A crossing whose feet are free with respect to the three rim segments. -/
def IsFreeCrossed (G : SimpleGraph V) (T : List V) (segment : Fin 3 → Set V) : Prop :=
  ∃ (a b c d : V) (p : G.Walk a b) (q : G.Walk c d),
    HP25.IsCrossing G T p q ∧ FreeCrossFeet segment a b c d

theorem IsFreeCrossed.isCrossed {T : List V} {S : Fin 3 → Set V}
    (h : IsFreeCrossed G T S) : HP25.IsCrossed G T := by
  obtain ⟨a,b,c,d,p,q,hcross,_⟩ := h
  exact ⟨a,b,c,d,p,q,hcross⟩

private theorem freeCrossFeet_shift {S : Fin 3 → Set V} {a b c d : V}
    (h : FreeCrossFeet S a b c d) : FreeCrossFeet S d c a b := by
  refine ⟨fun i => ⟨fun h' => (h.1 i).2 h'.symm, (h.1 i).1⟩, ?_⟩
  intro i
  obtain ⟨x, hx, haway⟩ := h.2 i
  exact ⟨x, by simpa [or_comm, or_left_comm, or_assoc] using hx, haway⟩

private theorem freeCrossed_unrotate_one {x : V} {t : List V} {S : Fin 3 → Set V}
    (h : IsFreeCrossed G (t ++ [x]) S) : IsFreeCrossed G (x :: t) S := by
  obtain ⟨a,b,c,d,p,q,hcross,hfree⟩ := h
  obtain ⟨⟨i,r,j,s,hir,hrj,hjs,ha,hc,hb,hd⟩,hp,hq,hdisj⟩ := hcross
  have hmem : ∀ y, y ∈ t ++ [x] ↔ y ∈ x :: t := fun y => by simp [or_comm]
  rw [HP25.isTPath_congr hmem] at hp hq
  have hs : s ≤ t.length := by
    have := (List.getElem?_eq_some_iff.mp hd).1
    simp at this
    omega
  have hshift {m : ℕ} {y : V} (hm : m < t.length) (h : (t ++ [x])[m]? = some y) :
      (x :: t)[m + 1]? = some y := by
    rw [List.getElem?_append_left hm] at h
    simpa using h
  rcases Nat.lt_or_eq_of_le hs with hs | hs
  · exact ⟨a,b,c,d,p,q, ⟨⟨i+1,r+1,j+1,s+1,by omega,by omega,by omega,
      hshift (by omega) ha,hshift (by omega) hc,hshift (by omega) hb,hshift hs hd⟩,
      hp,hq,hdisj⟩,hfree⟩
  · subst s
    have he : d = x := by
      rw [List.getElem?_append_right le_rfl] at hd
      simpa using hd.symm
    subst d
    refine ⟨x,c,a,b,q.reverse,p,⟨⟨0,i+1,r+1,j+1,by omega,by omega,by omega,
      rfl,hshift (by omega) ha,hshift (by omega) hc,hshift (by omega) hb⟩,
      hq.reverse,hp,?_⟩,freeCrossFeet_shift hfree⟩
    rw [Walk.support_reverse]
    exact List.disjoint_reverse_left.mpr hdisj.symm

theorem IsFreeCrossed.of_rotate {T : List V} {S : Fin 3 → Set V} :
    ∀ k, IsFreeCrossed G (T.rotate k) S → IsFreeCrossed G T S
  | 0, h => by simpa using h
  | k + 1, h => by
    refine IsFreeCrossed.of_rotate k ?_
    rw [← List.rotate_rotate] at h
    cases hT : T.rotate k with
    | nil => rw [hT] at h; simpa using h
    | cons x t =>
      rw [hT, List.rotate_cons_succ, List.rotate_zero] at h
      exact freeCrossed_unrotate_one h

theorem IsFreeCrossed.of_isRotated {T L : List V} {S : Fin 3 → Set V}
    (hR : T ~r L) (h : IsFreeCrossed G L S) : IsFreeCrossed G T S := by
  obtain ⟨k,hk⟩ := hR
  exact IsFreeCrossed.of_rotate k (hk.symm ▸ h)

/-- Relabelling the three segments preserves freedom. -/
theorem IsFreeCrossed.reindex_segments {T : List V} {S : Fin 3 → Set V}
    (h : IsFreeCrossed G T S) (e : Fin 3 ≃ Fin 3) : IsFreeCrossed G T (S ∘ e) := by
  obtain ⟨a,b,c,d,p,q,hCross,hPair,hEach⟩ := h
  refine ⟨a,b,c,d,p,q,hCross,fun i => hPair (e i), fun i => ?_⟩
  obtain ⟨x,hx,hn⟩ := hEach (e i)
  exact ⟨x,hx,fun j h => hn (e j) (e.injective.ne h)⟩

end Paper2.Surfaces.HegdeThomas
