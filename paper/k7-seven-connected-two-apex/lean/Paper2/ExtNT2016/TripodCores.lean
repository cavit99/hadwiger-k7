module

public import Paper2.Basic
import Paper2.ExtNT2016.RungBags

/-! Moving the feet of two disjoint connected tripods. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph
open scoped BigOperators

variable {V : Type} {G : SimpleGraph V}

/-- Two disjoint connected cores touching the same three distinct feet. -/
structure TripodCores (G : SimpleGraph V) (feet : Fin 3 → V) (region : Set V) where
  first : Set V
  second : Set V
  first_connected : (G.induce first).Connected
  second_connected : (G.induce second).Connected
  first_subset : first ⊆ region
  second_subset : second ⊆ region
  disjoint : Disjoint first second
  feet_distinct : Function.Injective feet
  feet_outside : ∀ j, feet j ∉ first ∧ feet j ∉ second
  first_attaches : ∀ j, ∃ x ∈ first, G.Adj x (feet j)
  second_attaches : ∀ j, ∃ x ∈ second, G.Adj x (feet j)

def walkPrefixVerts {x y : V} (p : G.Walk x y) : Set V := {z | z ∈ p.dropLast.support}

private theorem terminal_not_mem_walkPrefix {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (hn : ¬ p.Nil) : y ∉ walkPrefixVerts p := by
  intro hy
  have h := hp.support_nodup
  rw [← p.support_dropLast_concat hn] at h
  exact List.disjoint_of_nodup_append h hy (by simp)

/-- Advance one common foot using two disjoint approaches to its new
location. The old foot is absorbed into the second core. -/
theorem TripodCores.advance {feet : Fin 3 → V} {region : Set V} (A : TripodCores G feet region)
    (i : Fin 3) {x y : V} (hx : x ∈ A.first)
    (hy₁ : y ∉ A.first) (hy₂ : y ∉ A.second) (hyf : y ∉ range feet)
    (P : G.Walk x y) (Q : G.Walk (feet i) y)
    (hp : P.IsPath) (hq : Q.IsPath) (hnp : ¬ P.Nil) (hnq : ¬ Q.Nil)
    (hpR : walkPrefixVerts P ⊆ region) (hqR : walkPrefixVerts Q ⊆ region)
    (hp₂ : Disjoint (walkPrefixVerts P) A.second)
    (hq₁ : Disjoint (walkPrefixVerts Q) A.first)
    (hpq : Disjoint (walkPrefixVerts P) (walkPrefixVerts Q))
    (hpf : Disjoint (walkPrefixVerts P) (range feet))
    (hqf : ∀ j ≠ i, feet j ∉ walkPrefixVerts Q) :
    ∃ B : TripodCores G (Function.update feet i y) region,
      B.first = A.first ∪ walkPrefixVerts P ∧ B.second = A.second ∪ walkPrefixVerts Q := by
  classical
  have hpc : (G.induce (walkPrefixVerts P)).Connected := P.dropLast.connected_induce_support
  have hqc : (G.induce (walkPrefixVerts Q)).Connected := Q.dropLast.connected_induce_support
  have hfirst := induce_union_connected A.first_connected.preconnected hpc.preconnected
    ⟨x, hx, P.dropLast.start_mem_support⟩
  obtain ⟨q, hqA, hqedge⟩ := A.second_attaches i
  have hsecond := connected_induce_union A.second_connected.preconnected hqc.preconnected
    hqA Q.dropLast.start_mem_support hqedge
  have hd : Disjoint (A.first ∪ walkPrefixVerts P) (A.second ∪ walkPrefixVerts Q) := by
    apply Set.disjoint_left.mpr
    rintro z (h | h) (h' | h')
    · exact Set.disjoint_left.mp A.disjoint h h'
    · exact Set.disjoint_left.mp hq₁ h' h
    · exact Set.disjoint_left.mp hp₂ h h'
    · exact Set.disjoint_left.mp hpq h h'
  refine ⟨⟨A.first ∪ walkPrefixVerts P, A.second ∪ walkPrefixVerts Q, hfirst, hsecond,
    union_subset A.first_subset hpR, union_subset A.second_subset hqR, hd, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro j k h
    by_cases hj : j = i
    · subst j
      by_contra! hk
      rw [Function.update_self, Function.update_of_ne (fun he => hk he.symm)] at h
      exact hyf ⟨k, h.symm⟩
    · by_cases hk : k = i
      · subst k
        rw [Function.update_of_ne hj, Function.update_self] at h
        exact (hyf ⟨j, h⟩).elim
      · rw [Function.update_of_ne hj, Function.update_of_ne hk] at h
        exact A.feet_distinct h
  · intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact ⟨fun h => h.elim hy₁ (terminal_not_mem_walkPrefix P hp hnp),
        fun h => h.elim hy₂ (terminal_not_mem_walkPrefix Q hq hnq)⟩
    · rw [Function.update_of_ne hj]
      exact ⟨fun h => h.elim (A.feet_outside j).1 (fun hz => Set.disjoint_left.mp hpf hz (mem_range_self j)),
        fun h => h.elim (A.feet_outside j).2 (hqf j hj)⟩
  · intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact ⟨P.penultimate, Or.inr P.dropLast.end_mem_support, P.adj_penultimate hnp⟩
    · rw [Function.update_of_ne hj]
      obtain ⟨u, hu, huj⟩ := A.first_attaches j
      exact ⟨u, Or.inl hu, huj⟩
  · intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact ⟨Q.penultimate, Or.inr Q.dropLast.end_mem_support, Q.adj_penultimate hnq⟩
    · rw [Function.update_of_ne hj]
      obtain ⟨u, hu, huj⟩ := A.second_attaches j
      exact ⟨u, Or.inl hu, huj⟩

/-- Among the admissible positions of the three feet along their fixed
tails, choose cores maximising the total position of the feet. -/
theorem exists_maximal_tripod_cores (bound : Fin 3 → ℕ)
    (point : (∀ i, Fin (bound i + 1)) → Fin 3 → V)
    (outer : (∀ i, Fin (bound i + 1)) → Set V) (region : Set V)
    (h : ∃ (p : ∀ i, Fin (bound i + 1)) (C : TripodCores G (point p) region),
      Disjoint C.first (outer p) ∧ Disjoint C.second (outer p)) :
    ∃ (p : ∀ i, Fin (bound i + 1)) (C : TripodCores G (point p) region),
      Disjoint C.first (outer p) ∧ Disjoint C.second (outer p) ∧
      ∀ (q : ∀ i, Fin (bound i + 1)) (D : TripodCores G (point q) region),
        Disjoint D.first (outer q) → Disjoint D.second (outer q) →
        (∑ i, (q i).val) ≤ ∑ i, (p i).val := by
  classical
  let count (p : ∀ i, Fin (bound i + 1)) := ∑ i, (p i).val
  let ok (n : ℕ) :=
    ∃ (p : ∀ i, Fin (bound i + 1)) (C : TripodCores G (point p) region),
      Disjoint C.first (outer p) ∧ Disjoint C.second (outer p) ∧ count p = n
  have hbound (p : ∀ i, Fin (bound i + 1)) : count p ≤ ∑ i, bound i :=
    Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (p i).isLt
  obtain ⟨p₀, C₀, h₁, h₂⟩ := h
  obtain ⟨p, C, hp₁, hp₂, hmax⟩ := Nat.findGreatest_spec (P := ok) (hbound p₀)
    ⟨p₀, C₀, h₁, h₂, rfl⟩
  refine ⟨p, C, hp₁, hp₂, fun q D hD₁ hD₂ => ?_⟩
  change count q ≤ count p
  rw [hmax]
  exact Nat.le_findGreatest (P := ok) (hbound q) ⟨q, D, hD₁, hD₂, rfl⟩

end Paper2.ExtNT2016
