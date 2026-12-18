import Section6Pilot.OrderFamilyBase
import PaperFour.TripleDominate

/-! Selector semantics for the selected ordering clauses, rules.py:435,440.
I joins z, J joins t.  Each selected 440 has a singleton unjoined shore
seeing the marked pair: the option merging this shore with pq is absent. -/
namespace Section6Pilot.OrderFamily
open C21 C21.Graph Finset Section6Pilot.Trade
open scoped Classical
variable {G : Graph} {A B T U I J : Finset (Fin G.n)} {p q z t : Fin G.n}
  (e : Fin 7 ≃ ↥T)

def hits (G : Graph) (J : Finset (Fin G.n)) (p q : Fin G.n) : Prop :=
  ∃ x ∈ J, G.graph.Adj x p ∨ G.graph.Adj x q

def Split (G : Graph) {T : Finset (Fin G.n)} (e : Fin 7 ≃ ↥T)
    (A B : Finset (Fin G.n)) (p q z t : Fin G.n) (I J : Finset (Fin G.n)) : Prop :=
  (∀ x ∈ I, ¬ G.graph.Adj x z) ∧ (∀ x ∈ J, ¬ G.graph.Adj x t) ∧
  Own G e A (pattern p q z t (fun x => if x ∈ I then 0 else 5) 1 1 2 3) ∧
  (hits G J p q → Own G e B (pattern p q z t (fun x => if x ∈ I then 2 else 0) 1 1 2 3)) ∧
  (hits G I p q → Own G e B (pattern p q z t (fun x => if x ∈ J then 3 else 0) 1 1 2 3))

def Selected (G : Graph) {T : Finset (Fin G.n)} (e : Fin 7 ≃ ↥T)
    (A B U : Finset (Fin G.n)) (p q z t : Fin G.n) : Prop :=
  ∃ x ∈ U, Split G e A B p q z t (U.erase x) {x} ∨ Split G e A B p q z t {x} (U.erase x)

theorem select (card : U.card = 3) (ni : I.Nonempty) (nj : J.Nonempty)
    (d : Disjoint I J) (u : I ∪ J = U) (s : Split G e A B p q z t I J) :
    Selected G e A B U p q z t := by
  have h := card_union_of_disjoint d
  rw [u,card] at h
  have := card_pos.mpr ni
  have := card_pos.mpr nj
  rcases (show I.card = 1 ∨ J.card = 1 by omega) with h'|h'
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h'
    have out : x ∉ J := disjoint_left.mp d (mem_singleton_self x)
    rw [← u, singleton_union]
    exact ⟨x,mem_insert_self _ _,Or.inr (by rwa [erase_insert out])⟩
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h'
    have out : x ∉ I := disjoint_right.mp d (mem_singleton_self x)
    rw [← u, union_comm, singleton_union]
    exact ⟨x,mem_insert_self _ _,Or.inl (by rwa [erase_insert out])⟩

theorem join
    (nd : [p,q,z,t].Nodup) (part : T = U ∪ {p,q,z,t}) (dis : Disjoint U {p,q,z,t})
    (u : I ∪ J = U) (b : Fin G.n → Fin 6) (hb : Proper G (B ∪ T) b)
    (bp : b p = 1) (bq : b q = 1) (bz : b z = 2) (bt : b t = 3)
    (a : Fin 6) (ha : a = 2 ∨ a = 3)
    (bi : ∀ x ∈ I, b x = a) (bj : ∀ x ∈ J, ∀ y ∈ J, b x = b y)
    (diff : ∀ x ∈ J, b x ≠ 2 ∧ b x ≠ 3) (hit : hits G J p q) :
    Own G e B (pattern p q z t (fun x => if x ∈ I then a else 0) 1 1 2 3) := by
  obtain ⟨v,hv,h⟩ := hit
  have hvT : v ∈ B ∪ T := by simp [part,← u,hv]
  have h1 : b v ≠ 1 := by
    rcases h with h|h
    · exact fun eq => hb v hvT p (by simp [part]) h (eq.trans bp.symm)
    · exact fun eq => hb v hvT q (by simp [part]) h (eq.trans bq.symm)
  let σ := Equiv.swap (b v) 0
  have s1 : σ 1 = 1 := Equiv.swap_apply_of_ne_of_ne h1.symm (by decide)
  have s2 : σ 2 = 2 := Equiv.swap_apply_of_ne_of_ne (diff v hv).1.symm (by decide)
  have s3 : σ 3 = 3 := Equiv.swap_apply_of_ne_of_ne (diff v hv).2.symm (by decide)
  apply (pattern_iff e nd part dis _ _ _ _ _).mpr
  refine ⟨σ ∘ b,fun x hx y hy f => σ.injective.ne (hb x hx y hy f),?_,
    by simp [bp,s1],by simp [bq,s1],by simp [bz,s2],by simp [bt,s3]⟩
  intro x hx
  change σ (b x) = _
  split
  · rename_i hi
    rw [bi x hi]
    rcases ha with rfl|rfl <;> assumption
  · rename_i hi
    rw [bj x ((mem_union.mp (u.symm ▸ hx : x ∈ I ∪ J)).resolve_left hi) v hv]
    exact Equiv.swap_apply_left _ _

/-- The opposite colouring cannot give the common joined colour to
the unjoined shore as well, by the independence-number bound. -/
theorem avoids (card : U.card = 3) (sub : U ⊆ T)
    (alpha : ∀ H ⊆ T, G.graph.IsIndepSet (↑H : Set (Fin G.n)) → H.card ≤ 3)
    (u : I ∪ J = U) (b : Fin G.n → Fin 6) (hb : Proper G (B ∪ T) b)
    (v : Fin G.n) (hv : v ∈ T) (out : v ∉ U)
    (bi : ∀ x ∈ I, b x = b v) (bj : ∀ x ∈ J, ∀ y ∈ J, b x = b y) :
    ∀ x ∈ J, b x ≠ b v := by
  intro x hx eq
  have mono : ∀ y ∈ insert v U, b y = b v := by
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · rfl
    rw [← u] at hy
    exact (mem_union.mp hy).elim (bi y) fun hy' => (bj y hy' x hx).trans eq
  have ss := insert_subset hv sub
  have h := alpha _ ss (by
    intro y hy w hw _ adj
    exact hb y (mem_union_right _ (ss hy)) w (mem_union_right _ (ss hw)) adj
      ((mono y hy).trans (mono w hw).symm))
  rw [card_insert_of_notMem out,card] at h
  omega

#print axioms select
#print axioms join
#print axioms avoids
end Section6Pilot.OrderFamily
