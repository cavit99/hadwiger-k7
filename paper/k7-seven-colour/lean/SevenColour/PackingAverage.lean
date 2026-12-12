import SevenColour.PackingChord
import SevenColour.MatchingBudget

/-! One-cycle averaging. The boundary term counts ordered opposite pairs
from a fixed matching to all edges in the cycles already processed. -/
namespace SevenColour.Packing
open C21 C21.Graph Finset Opponents Matching
open scoped Classical

theorem average_step (k n a b c d g : ℕ) (pos : 1 ≤ k) (size : n = 2*k+1)
    (capacity : c + d + g ≤ 2*n)
    (avg : n * (a + 8*k) ≤ n*b + 4*(k*c) + 2*((k-1)*d) + k*g) :
    a + 2*n ≤ b + c := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have bound := Nat.mul_le_mul_left (2*l+1) capacity
  have goal : n * (a + 2*n) ≤ n * (b+c) := by
    rw [Nat.succ_sub_one] at avg
    simp only [size,Nat.succ_eq_add_one,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,
      Nat.mul_assoc] at avg bound ⊢
    simp only [Nat.mul_left_comm l 2,Nat.mul_left_comm l 8] at avg bound ⊢
    omega
  exact Nat.le_of_mul_le_mul_left goal (by omega)

variable {G : Graph} {M N P : Finset (Pair G)}

noncomputable def cross (G : Graph) (M N : Finset (Pair G)) :=
  ∑ e ∈ M, ∑ f ∈ N, charge G e f

theorem cross_symm (G : Graph) (M N : Finset (Pair G)) : cross G M N = cross G N M := by
  unfold cross
  rw [sum_comm]
  exact sum_congr rfl fun f _ => sum_congr rfl fun e _ => charge_symm G e f

theorem cross_left (G : Graph) (P : Finset (Pair G)) {M N : Finset (Pair G)} (d : Disjoint M N) :
    cross G (M ∪ N) P = cross G M P + cross G N P := sum_union d

theorem cross_right (G : Graph) (P : Finset (Pair G)) {M N : Finset (Pair G)} (d : Disjoint M N) :
    cross G P (M ∪ N) = cross G P M + cross G P N := by
  rw [cross_symm,cross_left _ _ d,cross_symm _ M,cross_symm _ N]

theorem diagonal (G : Graph) (M : Finset (Pair G)) : cross G M M = conflicts G M :=
  (sum_conflicts G M).symm

theorem conflicts_union (G : Graph) {M N : Finset (Pair G)} (d : Disjoint M N) :
    conflicts G (M ∪ N) = conflicts G M + 2 * cross G N M + conflicts G N := by
  rw [← diagonal,cross_left _ _ d,cross_right _ _ d,cross_right _ _ d,
    diagonal,diagonal,cross_symm _ M N]
  omega

theorem separated {U V : Finset (Fin G.n)} (a : On G M U) (b : On G N V)
    (dis : Disjoint U V) : Disjoint M N :=
  disjoint_left.mpr fun f m n => disjoint_left.mp dis
    (a f m (mem_insert_self _ _)) (b f n (mem_insert_self _ _))

def arcs {n : ℕ} (t : Fin n → Fin n) (U : Finset (Fin n)) := U.image fun x => (x,t x)

theorem arcs_on {U : Finset (Fin G.n)} {t : Fin G.n → Fin G.n} (cl : Closed t U) :
    On G (arcs t U) U := by
  intro f m
  obtain ⟨x,a,rfl⟩ := mem_image.mp m
  intro v h
  simp only [Ends,mem_insert,mem_singleton] at h
  rcases h with rfl | rfl
  · exact a
  exact cl _ a

theorem arcs_size {n : ℕ} (t : Fin n → Fin n) (U : Finset (Fin n)) :
    (arcs t U).card = U.card := card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)

def Budget (G : Graph) (t : Fin G.n → Fin G.n) (p : ℕ) (V : Finset (Fin G.n)) :=
  ∀ N, Fixed G N → On G N Vᶜ →
    8 * N.card + 2 * V.card ≤ 4*p + 2*conflicts G N + cross G N (arcs t V)

#print axioms average_step

variable {t : Fin G.n → Fin G.n} {V C : Finset (Fin G.n)} {p k : ℕ}

structure Samples (G : Graph) (t : Fin G.n → Fin G.n) (C : Finset (Fin G.n))
    (k : ℕ) (pick : Fin G.n → Finset (Pair G)) : Prop where
  valid : ∀ x ∈ C, Fixed G (pick x) ∧ On G (pick x) C ∧ (pick x).card = k
  external : ∀ N, (∑ x ∈ C, cross G (pick x) N) = k * cross G (arcs t C) N
  internal : (∑ x ∈ C, conflicts G (pick x)) ≤ (k-1) * conflicts G (arcs t C)

theorem budget_step (budget : Budget G t p V) (cl : Closed t V) (cc : Closed t C)
    (sep : Disjoint V C) (size : C.card = 2*k+1) (pos : 1 ≤ k)
    {pick} (s : Samples G t C k pick)
    (cap : ∀ N, Fixed G N → On G N (V ∪ C)ᶜ →
      cross G (arcs t C) N + conflicts G (arcs t C) + cross G (arcs t C) (arcs t V) ≤ 2*C.card) :
    Budget G t p (V ∪ C) := by
  intro N fixed outside
  have outV : On G N Vᶜ := fun f m v a => mem_compl.mpr fun h =>
    mem_compl.mp (outside f m a) (mem_union_left _ h)
  have outC : On G N Cᶜ := fun f m v a => mem_compl.mpr fun h =>
    mem_compl.mp (outside f m a) (mem_union_right _ h)
  let a := 8*N.card + 2*V.card
  let b := 4*p + 2*conflicts G N + cross G N (arcs t V)
  have point (x) (m : x ∈ C) : a + 8*k ≤ b + 4*cross G (pick x) N +
      2*conflicts G (pick x) + cross G (pick x) (arcs t V) := by
    obtain ⟨valid,onC,count⟩ := s.valid x m
    obtain ⟨join,card⟩ := fixed.join valid outC onC disjoint_compl_left
    have onV : On G (N ∪ pick x) Vᶜ := by
      intro f h v hv
      rcases mem_union.mp h with t | t
      · exact outV _ t hv
      exact mem_compl.mpr (disjoint_left.mp sep.symm (onC _ t hv))
    have d := separated outC onC disjoint_compl_left
    have bound := budget _ join onV
    rw [card,count,conflicts_union G d,cross_left G _ d] at bound
    unfold a b
    omega
  have avg := sum_le_sum point
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,
    smul_eq_mul,← mul_sum,← mul_sum,s.external,s.external] at avg
  have le := s.internal
  have step := average_step k C.card a b _ _ _ pos size (cap N fixed outside) (by omega)
  have dis : Disjoint (arcs t V) (arcs t C) := separated (arcs_on (G := G) cl) (arcs_on cc) sep
  have split : arcs t (V ∪ C) = arcs t V ∪ arcs t C := image_union _ _
  rw [card_union_of_disjoint sep,split,cross_right G _ dis,cross_symm G N (arcs t C)]
  unfold a b at step
  omega

#print axioms budget_step
end SevenColour.Packing
