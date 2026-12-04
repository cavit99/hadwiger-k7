module

public import Paper2.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

public section

namespace Paper2.ExtBridges

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- A segment of a walk, including both of its ends. -/
def walkInterval {a b : V} (p : G.Walk a b) (i j : ℕ) (hij : i ≤ j) :
    G.Walk (p.getVert i) (p.getVert j) :=
  ((p.drop i).take (j - i)).copy rfl (by rw [Walk.drop_getVert, Nat.add_sub_of_le hij])

theorem mem_walkInterval {a b z : V} (p : G.Walk a b) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ p.length) :
    z ∈ (walkInterval p i j hij).support ↔ ∃ k, i ≤ k ∧ k ≤ j ∧ p.getVert k = z := by
  have hlen : j - i ≤ (p.drop i).length := by rw [Walk.drop_length]; omega
  simp only [walkInterval, Walk.support_copy, Walk.mem_support_iff_exists_getVert,
    Walk.take_length, min_eq_left hlen, Walk.take_getVert]
  constructor
  · rintro ⟨k, hk, hkl⟩
    refine ⟨i + k, by omega, by omega, ?_⟩
    simpa only [min_eq_right hkl, Walk.drop_getVert] using hk
  · rintro ⟨k, hik, hkj, hk⟩
    have hl : k - i ≤ j - i := by omega
    refine ⟨k - i, ?_, hl⟩
    simpa only [min_eq_right hl, Walk.drop_getVert, Nat.add_sub_of_le hik] using hk

theorem walkInterval_isPath_of_isCycle {a : V} {p : G.Walk a a} (hp : p.IsCycle)
    {i j : ℕ} (hij : i ≤ j) (h : 0 < i ∨ j < p.length) :
    (walkInterval p i j hij).IsPath := by
  unfold walkInterval
  rw [Walk.isPath_copy]
  rcases h with hi | hj
  · exact (hp.isPath_drop hi).take _
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa only [Walk.isPath_def, Nat.sub_zero, Walk.support_take,
        Walk.drop_support_eq_support_drop_min, Nat.zero_min, List.drop_zero] using hp.isPath_take hj
    · exact (hp.isPath_drop hi).take _

/-- The four arcs of a cycle, indexed by their first roots in cyclic order. -/
structure FourRootRim (G : SimpleGraph V) (r : Fin 4 ↪ V) where
  arc : ∀ i : Fin 4, G.Walk (r i) (r (i + 1))
  isPath : ∀ i, (arc i).IsPath
  root_mem : ∀ {i j}, r j ∈ (arc i).support → j = i ∨ j = i + 1
  intersect : ∀ {i j}, i ≠ j → ∀ {v}, v ∈ (arc i).support → v ∈ (arc j).support →
    v ∈ range r

theorem fourRootRim_of_cycle {x : Fin 4 ↪ V} {p : G.Walk (x 0) (x 0)} (hp : p.IsCycle)
    (roots : ∀ i, x i ∈ p.support) :
    ∃ e : Equiv.Perm (Fin 4), Nonempty (FourRootRim G (e.toEmbedding.trans x)) := by
  classical
  let idx (i : Fin 4) : ℕ := p.support.idxOf (x i)
  have getIdx (i : Fin 4) : p.getVert (idx i) = x i := p.getVert_support_idxOf (roots i)
  have idxZero : idx 0 = 0 := by
    cases p <;> simp [idx, Walk.support]
  have idxLt (i : Fin 4) : idx i < p.length := by
    by_cases h : i = 0
    · rw [h, idxZero]
      have := hp.three_le_length
      omega
    have hk : idx i < p.support.length := List.idxOf_lt_length_of_mem (roots i)
    rw [Walk.length_support] at hk
    by_contra! hge
    have he : x i = x 0 := (getIdx i).symm.trans (p.getVert_of_length_le hge)
    exact h (x.injective he)
  have idxInj : Function.Injective idx := fun i j h =>
    x.injective ((getIdx i).symm.trans ((congrArg p.getVert h).trans (getIdx j)))
  let S := Finset.univ.image idx
  have hS : S.card = 4 := by simp [S, Finset.card_image_of_injective _ idxInj]
  let f : Fin 4 → ↥S := fun i => ⟨idx i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let I : Fin 4 ≃ ↥S := Equiv.ofBijective f ⟨fun _ _ h => idxInj (congrArg Subtype.val h), by
    intro ⟨v, hv⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨i, rfl⟩⟩
  let K := S.orderIsoOfFin hS
  let e := K.toEquiv.trans I.symm
  let pos (i : Fin 4) : ℕ := (K i).val
  have hsort : StrictMono pos := K.strictMono
  have hidx (i : Fin 4) : idx (e i) = pos i := congrArg Subtype.val (I.apply_symm_apply (K i))
  have hpos (i : Fin 4) : p.getVert (pos i) = x (e i) := by rw [← hidx]; exact getIdx _
  have hlt (i : Fin 4) : pos i < p.length := by rw [← hidx]; exact idxLt _
  have hzero : pos 0 = 0 := by
    have hmin := hsort.monotone (Fin.zero_le (e.symm 0))
    rw [← hidx (e.symm 0), e.apply_symm_apply, idxZero] at hmin
    exact Nat.eq_zero_of_le_zero hmin
  let last (i : Fin 4) := if i = 3 then p.length else pos (i + 1)
  have h01 : pos 0 < pos 1 := hsort (by decide)
  have h12 : pos 1 < pos 2 := hsort (by decide)
  have h23 : pos 2 < pos 3 := hsort (by decide)
  have h3 := hlt 3
  have hstep (i : Fin 4) : pos i < last i := by
    fin_cases i
    · simpa [last, Fin.reduceAdd] using h01
    · simpa [last, Fin.reduceAdd] using h12
    · simpa [last, Fin.reduceAdd] using h23
    · simpa [last] using h3
  have hlast (i : Fin 4) : last i ≤ p.length := by
    unfold last
    split
    · rfl
    · exact (hlt _).le
  have hend (i : Fin 4) : p.getVert (last i) = x (e (i + 1)) := by
    by_cases hi : i = 3
    · subst i
      change p.getVert (last 3) = x (e 0)
      rw [show last 3 = p.length by simp [last], Walk.getVert_length, ← hpos, hzero,
        Walk.getVert_zero]
    · rw [show last i = pos (i + 1) from ite_eq_right hi]
      exact hpos (i + 1)
  let arc (i : Fin 4) :=
    (walkInterval p (pos i) (last i) (hstep i).le).copy (hpos i) (hend i)
  have harc (i : Fin 4) (z : V) :
      z ∈ (arc i).support ↔ ∃ k, pos i ≤ k ∧ k ≤ last i ∧ p.getVert k = z := by
    rw [Walk.support_copy, mem_walkInterval p (hstep i).le (hlast i)]
  have position_eq (i j : ℕ) (hi : i < p.length) (hj : j < p.length)
      (h : p.getVert i = p.getVert j) : i = j :=
    hp.getVert_injOn' (by change i ≤ p.length - 1; omega)
      (by change j ≤ p.length - 1; omega) h
  refine ⟨e, ⟨⟨arc, ?_, ?_, ?_⟩⟩⟩
  · intro i
    change ((walkInterval p (pos i) (last i) (hstep i).le).copy (hpos i) (hend i)).IsPath
    rw [Walk.isPath_copy]
    apply walkInterval_isPath_of_isCycle hp
    by_cases hi : i = 3
    · subst i
      exact Or.inl (by omega)
    · exact Or.inr (by simpa only [last, ite_eq_right hi] using hlt (i + 1))
  · intro i j hj
    obtain ⟨k, hik, hkj, hk⟩ := (harc i _).mp hj
    by_cases hkl : k < p.length
    · have he : k = pos j := position_eq _ _ hkl (hlt j) (hk.trans (hpos j).symm)
      subst k
      fin_cases i <;> fin_cases j <;> simp [last, Fin.reduceAdd] at * <;> omega
    · have he : k = p.length := by have := hlast i; omega
      have hi : i = 3 := by
        by_contra hi
        have hli : last i = pos (i + 1) := ite_eq_right hi
        have := hlt (i + 1)
        omega
      subst i
      right
      change j = 0
      have e0 : p.getVert (pos j) = p.getVert (pos 0) := by
        change p.getVert k = x (e j) at hk
        rw [hpos, ← hk, he, Walk.getVert_length, hzero, Walk.getVert_zero]
      exact hsort.injective (position_eq _ _ (hlt _) (hlt _) e0)
  · intro i j hij z hzi hzj
    obtain ⟨k, hik, hki, hk⟩ := (harc i _).mp hzi
    obtain ⟨l, hjl, hlj, hl⟩ := (harc j _).mp hzj
    by_cases hkl : k < p.length ∧ l < p.length
    · have he := position_eq _ _ hkl.1 hkl.2 (hk.trans hl.symm)
      subst l
      have endpt : k = pos i ∨ k = pos j := by
        fin_cases i <;> fin_cases j <;> simp [last, Fin.reduceAdd] at * <;> omega
      rcases endpt with h | h
      · exact ⟨i, (hpos i).symm.trans (h ▸ hk)⟩
      · exact ⟨j, (hpos j).symm.trans (h ▸ hk)⟩
    · have he : k = p.length ∨ l = p.length := by
        have := hlast i
        have := hlast j
        omega
      refine ⟨0, ?_⟩
      rw [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, ← hpos, hzero,
        Walk.getVert_zero]
      rcases he with h | h
      · simpa only [h, Walk.getVert_length] using hk
      · simpa only [h, Walk.getVert_length] using hl

end Paper2.ExtBridges
