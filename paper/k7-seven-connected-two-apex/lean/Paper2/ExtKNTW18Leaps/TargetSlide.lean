module

public import Paper2.ExtKNTW18Leaps.SourceSlide
import Mathlib.Data.Fin.Rev
import GraphMinor.GM11.Walks

@[expose] public section

namespace Paper2.ExtKNTW18Leaps.OrderedLinkage

open Set Graph GraphMinor.Surface GraphMinor.GM09

variable {V E : Type} {G : Graph V E} {A B : Set V} {n : ℕ}

private def reverse (R : OrderedLinkage G A B n) : OrderedLinkage G B A n where
  length := R.length
  vertex i j := R.vertex i j.rev
  mem_graph i j := R.mem_graph i j.rev
  mem_source i j := by simpa [Fin.rev_eq_iff] using R.mem_target i j.rev
  mem_target i j := by simpa [Fin.rev_eq_iff] using R.mem_source i j.rev

private theorem reverse_zero (R : OrderedLinkage G A B n) (i : Fin n) :
    R.reverse.vertex i 0 = R.vertex i (Fin.last (R.length i)) :=
  congrArg (R.vertex i) (Fin.rev_zero (R.length i))

private theorem reverse_last (R : OrderedLinkage G A B n) (i : Fin n) :
    R.reverse.vertex i (Fin.last (R.reverse.length i)) = R.vertex i 0 :=
  congrArg (R.vertex i) (Fin.rev_last (R.length i))

private theorem reverse_at_rev (R : OrderedLinkage G A B n) (i : Fin n)
    (j : Fin (R.length i + 1)) : R.reverse.vertex i j.rev = R.vertex i j :=
  congrArg (R.vertex i) (Fin.rev_rev j)

private theorem reverse_order {R : OrderedLinkage G A B n} (i : Fin n) :
    List.ofFn (R.reverse.vertex i) = (List.ofFn (R.vertex i)).reverse := by
  apply List.ext_get (by simp [reverse])
  intro j hj hj'
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn,
    List.getElem_reverse, List.getElem_ofFn]
  change R.vertex i (Fin.rev ⟨j, _⟩) = R.vertex i ⟨_, _⟩
  apply congrArg (R.vertex i)
  apply Fin.ext
  simp [Fin.val_rev]

private theorem reverse_frame (R : OrderedLinkage G A B n) : R.reverse.frame = R.frame := by
  have hr (i : Fin n) : range (R.reverse.vertex i) = range (R.vertex i) := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.rev, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j.rev, by simp [reverse]⟩
  simp only [frame, hr, union_comm B A]

private theorem reverse_bridge {R : OrderedLinkage G A B n} {a b : V} :
    R.reverse.Bridge b a ↔ R.Bridge a b := by
  simp only [Bridge, reverse_frame]
  constructor <;> rintro ⟨P, hP, hfree⟩
  · exact ⟨P, hP.symm, fun z hz ha hb => hfree z hz hb ha⟩
  · exact ⟨P, hP.symm, fun z hz hb ha => hfree z hz ha hb⟩

private theorem reverse_back {R : OrderedLinkage G A B n} {a b : V} :
    R.reverse.Back b a ↔ R.Back a b := by
  constructor <;> rintro ⟨i, p, q, hpq, h₁, h₂⟩
  · exact ⟨i, q.rev, p.rev, Fin.rev_lt_rev.mpr hpq, h₂, h₁⟩
  · exact ⟨i, q.rev, p.rev, Fin.rev_lt_rev.mpr hpq, by simpa [reverse] using h₂,
      by simpa [reverse] using h₁⟩

private def reversePairs (l : List (V × V)) : List (V × V) :=
  l.reverse.map Prod.swap

private theorem reversePairs_involution (l : List (V × V)) :
    reversePairs (reversePairs l) = l := by
  simp [reversePairs, List.map_reverse, List.map_map, Function.comp_def]

private theorem reverse_chain {R : OrderedLinkage G A B n} {a b : V} {l : List (V × V)}
    (h : R.BridgeChain a b l) : R.reverse.BridgeChain b a (reversePairs l) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [reversePairs, List.head?_reverse, Option.map_map, Function.comp_def] using h.last
  · simpa [reversePairs, List.getLast?_reverse, Option.map_map, Function.comp_def] using h.first
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    exact reverse_bridge.mpr (h.paths p (List.mem_reverse.mp hp))
  · rw [reversePairs, List.isChain_map, List.isChain_reverse]
    simpa only [Prod.fst_swap, Prod.snd_swap, reverse_back] using h.backwards

private theorem reverse_skip {R : OrderedLinkage G A B n} {l : List (V × V)}
    (h : ∀ l₁ l₂ l₃ u v, l = l₁ ++ (u :: l₂) ++ (v :: l₃) →
      (¬ R.Bridge u.1 v.2) ∧ (l₂ ≠ [] → ¬ R.Back u.2 v.1)) :
    ∀ l₁ l₂ l₃ u v, reversePairs l = l₁ ++ (u :: l₂) ++ (v :: l₃) →
      (¬ R.reverse.Bridge u.1 v.2) ∧ (l₂ ≠ [] → ¬ R.reverse.Back u.2 v.1) := by
  intro l₁ l₂ l₃ u v he
  have hrev := congrArg reversePairs he
  rw [reversePairs_involution] at hrev
  have hdecomp : l = reversePairs l₃ ++ (v.swap :: reversePairs l₂) ++
      (u.swap :: reversePairs l₁) := by
    simpa [reversePairs, List.reverse_append, List.map_append, List.reverse_cons,
      List.append_assoc] using hrev
  obtain ⟨hB, hback⟩ := h _ _ _ _ _ hdecomp
  exact ⟨fun hb => hB (reverse_bridge.mp hb), fun hn hb => hback
    (by simpa [reversePairs] using hn) (reverse_back.mp hb)⟩

private def relabelWalk {u v x y : V} (hu : u = x) (hv : v = y)
    (W : GraphWalk G u v) : GraphWalk G x y := hu ▸ hv ▸ W

private theorem relabelWalk_support {u v x y : V} (hu : u = x) (hv : v = y)
    (W : GraphWalk G u v) : (relabelWalk hu hv W).support = W.support := by
  cases hu
  cases hv
  rfl

private def reverseWalk {R : OrderedLinkage G A B n} (i : Fin n)
    (W : GraphWalk G (R.vertex i 0) (R.vertex i (Fin.last (R.length i)))) :
    GraphWalk G (R.reverse.vertex i 0) (R.reverse.vertex i (Fin.last (R.reverse.length i))) :=
  relabelWalk (reverse_zero R i).symm (reverse_last R i).symm W.reverse

private theorem reverseWalk_support {R : OrderedLinkage G A B n} (i : Fin n)
    (W : GraphWalk G (R.vertex i 0) (R.vertex i (Fin.last (R.length i)))) :
    (reverseWalk i W).support = W.support.reverse := by
  rw [reverseWalk, relabelWalk_support, GraphWalk.support_reverse]

/-- If the last backward step starts at the target end of a spoke,
slide that target along the final bridge. The shortened chain ends
at the vacated target, and the other spokes retain their orders. -/
theorem shorten_last_backward_from_target {R : OrderedLinkage G A B n}
    (W : ∀ i, GraphWalk G (R.vertex i 0) (R.vertex i (Fin.last (R.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (R.vertex i))
    (hinj : Function.Injective fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2)
    (hAB : Disjoint A B) {a b c : V} (ha : a ∈ A) (hb : b ∈ B)
    (hfa : ∀ i j, R.vertex i j ≠ a) (hfb : ∀ i j, R.vertex i j ≠ b)
    {k : Fin n} {p : Fin (R.length k + 1)} (hp : p < Fin.last (R.length k))
    {pre : List (V × V)}
    (hchain : R.BridgeChain a b
      (pre ++ [(c, R.vertex k (Fin.last (R.length k))), (R.vertex k p, b)]))
    (hskip : ∀ l₁ l₂ l₃ u v,
      pre ++ [(c, R.vertex k (Fin.last (R.length k))), (R.vertex k p, b)] =
        l₁ ++ (u :: l₂) ++ (v :: l₃) →
        (¬ R.Bridge u.1 v.2) ∧ (l₂ ≠ [] → ¬ R.Back u.2 v.1)) :
    ∃ R' : OrderedLinkage G A B n,
      R'.BridgeChain a (R.vertex k (Fin.last (R.length k)))
        (pre ++ [(c, R.vertex k (Fin.last (R.length k)))]) ∧
      R'.vertex k 0 = R.vertex k 0 ∧ R'.vertex k (Fin.last (R'.length k)) = b ∧
      (∀ i j, R'.vertex i j ≠ a) ∧
      (∀ i j, R'.vertex i j ≠ R.vertex k (Fin.last (R.length k))) ∧
      (∀ i, i ≠ k → List.ofFn (R'.vertex i) = List.ofFn (R.vertex i)) ∧
      (∀ i, ∃ T : GraphWalk G (R'.vertex i 0) (R'.vertex i (Fin.last (R'.length i))),
        T.IsSimple ∧ T.support = List.ofFn (R'.vertex i)) := by
  have hshape : reversePairs
      (pre ++ [(c, R.vertex k (Fin.last (R.length k))), (R.vertex k p, b)]) =
        (b, R.reverse.vertex k p.rev) ::
          (R.reverse.vertex k 0, c) :: reversePairs pre := by
    simp [reversePairs, reverse_zero, reverse_at_rev, List.reverse_append]
  have hrW (i : Fin n) : (reverseWalk i (W i)).support =
      List.ofFn (R.reverse.vertex i) := by
    rw [reverseWalk_support, hW, reverse_order]
  have hrinj : Function.Injective
      (fun p : (i : Fin n) × Fin (R.reverse.length i + 1) => R.reverse.vertex p.1 p.2) := by
    rintro ⟨i, j⟩ ⟨k, l⟩ he
    have he' := hinj (a₁ := ⟨i, j.rev⟩) (a₂ := ⟨k, l.rev⟩) he
    obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.mp he'
    cases Fin.rev_injective (eq_of_heq hj)
    rfl
  have hrp : 0 < p.rev := by simpa using Fin.rev_lt_rev.mpr hp
  obtain ⟨Q, hQ, hQs, hQt, hfree₁, hfree₂, hother, hwalk⟩ :=
    shorten_first_backward_to_source (R := R.reverse)
      (fun i => reverseWalk i (W i)) hrW hrinj hAB.symm hb ha
      (fun i j => hfb i j.rev) (fun i j => hfa i j.rev)
      hrp (hshape ▸ reverse_chain hchain) (hshape ▸ reverse_skip hskip)
  have hQchain := reverse_chain hQ
  have hremaining : reversePairs
      ((R.reverse.vertex k 0, c) :: reversePairs pre) =
        pre ++ [(c, R.vertex k (Fin.last (R.length k)))] := by
    rw [show reversePairs ((R.reverse.vertex k 0, c) :: reversePairs pre) =
      reversePairs (reversePairs pre) ++ [(c, R.reverse.vertex k 0)] by
        simp [reversePairs, List.reverse_cons, List.map_append], reversePairs_involution]
    rw [reverse_zero]
  refine ⟨Q.reverse, ?_, ?_, ?_, fun i j => hfree₂ i j.rev, ?_, ?_, ?_⟩
  · rw [hremaining] at hQchain
    simpa only [reverse_zero] using hQchain
  · simpa only [reverse_zero, reverse_last] using hQt
  · simpa only [reverse_last] using hQs
  · intro i j
    change Q.vertex i j.rev ≠ R.vertex k (Fin.last (R.length k))
    rw [← reverse_zero R k]
    exact hfree₁ i j.rev
  · intro i hi
    rw [reverse_order, hother i hi, reverse_order, List.reverse_reverse]
  · intro i
    obtain ⟨T, hT, hTs⟩ := hwalk i
    refine ⟨reverseWalk i T, ?_, ?_⟩
    · change (reverseWalk i T).support.Nodup
      rw [reverseWalk_support]
      exact List.nodup_reverse.mpr hT
    · rw [reverseWalk_support, hTs, reverse_order]

end Paper2.ExtKNTW18Leaps.OrderedLinkage
