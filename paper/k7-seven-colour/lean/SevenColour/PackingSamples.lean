import SevenColour.PackingAverage

namespace SevenColour.Packing
open C21 C21.Graph Finset Opponents Matching Function
open scoped Classical

variable {G : Graph} {S C : Finset (Fin G.n)} {t : Fin G.n → Fin G.n} {k : ℕ}

def pick {n : ℕ} (t : Fin n → Fin n) (k : ℕ) (x : Fin n) :=
  (range k).image fun i => (t^[2*i] x,t (t^[2*i] x))

structure Cycle (G : Graph) (t : Fin G.n → Fin G.n) (C : Finset (Fin G.n)) (k : ℕ) : Prop where
  perm : Permutes G C t
  orbit : Orbit t C
  size : C.card = 2*k+1
  pos : 1 ≤ k

namespace Cycle

theorem distinct (h : Cycle G t C k) {x} (m : x ∈ C) {i j : ℕ}
    (a : i ≤ 2*k) (b : j ≤ 2*k) (eq : t^[i] x = t^[j] x) : i = j := by
  have tour := (h.perm.tour (Subset.refl _) h.orbit m).1
  have inj : Set.InjOn (fun i => t^[i] x) (↑(range C.card) : Set ℕ) :=
    card_image_iff.mp ((congrArg card tour).trans (card_range _).symm)
  exact inj (mem_range.mpr (by rw [h.size]; omega)) (mem_range.mpr (by rw [h.size]; omega)) eq

theorem inj (h : Cycle G t C k) {x} (m : x ∈ C) :
    Set.InjOn (fun i => (t^[2*i] x,t (t^[2*i] x))) (↑(range k) : Set ℕ) := by
  intro i a j b eq
  have l := mem_range.mp a
  have r := mem_range.mp b
  have d := h.distinct m (i := 2*i) (j := 2*j) (by omega) (by omega) (Prod.mk.inj eq).1
  omega

theorem sub (h : Cycle G t C k) {x} (m : x ∈ C) : pick t k x ⊆ arcs t C := by
  intro e a
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  exact mem_image.mpr ⟨_,h.orbit.closed.iter m (2*i),rfl⟩

theorem valid (h : Cycle G t C k) (x) (m : x ∈ C) :
    Fixed G (pick t k x) ∧ On G (pick t k x) C ∧ (pick t k x).card = k := by
  refine ⟨⟨?_,?_⟩,fun _ a => arcs_on h.orbit.closed _ (h.sub m a),
    (card_image_of_injOn (h.inj m)).trans (card_range k)⟩
  · intro e a f b ne
    obtain ⟨i,l,rfl⟩ := mem_image.mp a
    obtain ⟨j,r,rfl⟩ := mem_image.mp b
    have ij : i ≠ j := by rintro rfl; exact ne rfl
    rw [mem_range] at l r
    change Apart (G := G) (t^[2*i] x,t (t^[2*i] x)) (t^[2*j] x,t (t^[2*j] x))
    rw [← iterate_succ_apply' t (2*i),← iterate_succ_apply' t (2*j)]
    unfold Apart
    dsimp only
    refine ⟨?_,?_,?_,?_⟩ <;> intro eq <;>
      have d := h.distinct m (by omega) (by omega) eq <;> omega
  intro e a
  obtain ⟨v,b,rfl⟩ := mem_image.mp (h.sub m a)
  exact h.perm.edge _ b

theorem rotate (h : Cycle G t C k) (w : Fin G.n → ℕ) (i : ℕ) :
    (∑ x ∈ C, w (t^[i] x)) = ∑ x ∈ C, w x := by
  induction i generalizing w with
  | zero => rfl
  | succ i ih =>
    simp only [iterate_succ_apply']
    rw [ih (w := fun x => w (t x))]
    exact (sum_image h.perm.inj).symm.trans (by rw [h.perm.image])

theorem count (h : Cycle G t C k) (w : Pair G → ℕ) :
    (∑ x ∈ C, ∑ e ∈ pick t k x, w e) = k * ∑ e ∈ arcs t C, w e := by
  have eq (x) (m : x ∈ C) := sum_image (f := w) (h.inj m)
  unfold pick
  rw [sum_congr rfl eq,sum_comm,arcs,sum_image (show Set.InjOn (fun x => (x,t x)) (↑C : Set _) from
    fun _ _ _ _ e => (Prod.mk.inj e).1)]
  have same (i) (_ : i ∈ range k) := h.rotate (fun v => w (v,t v)) (2*i)
  rw [sum_congr rfl same,sum_const,smul_eq_mul,card_range]

theorem separate (h : Cycle G t C k) {e f : Pair G} (a : e ∈ arcs t C) (ne : e ≠ f) :
    ∃ x ∈ C, e ∈ pick t k x ∧ f ∉ pick t k x := by
  obtain ⟨x,m,rfl⟩ := mem_image.mp a
  have pos := h.pos
  have first : (x,t x) ∈ pick t k x := mem_image.mpr ⟨0,mem_range.mpr pos,rfl⟩
  by_cases b : f ∈ pick t k x
  · let y := t^[3] x
    have back := (h.perm.tour (Subset.refl _) h.orbit m).2
    have last : t^[2*(k-1)] y = x := by
      unfold y
      rw [← iterate_add_apply,show 2*(k-1)+3 = C.card by rw [h.size]; omega,back]
    refine ⟨y,h.orbit.closed.iter m 3,
      mem_image.mpr ⟨k-1,mem_range.mpr (by omega),by rw [last]⟩,?_⟩
    intro c
    obtain ⟨i,l,rfl⟩ := mem_image.mp b
    obtain ⟨j,r,eq⟩ := mem_image.mp c
    rw [mem_range] at l r
    by_cases endpt : j = k-1
    · rw [endpt,last] at eq
      exact ne eq
    have same : t^[2*j+3] x = t^[2*i] x :=
      (iterate_add_apply t _ _ _).trans (Prod.mk.inj eq).1
    have := h.distinct m (by omega) (by omega) same
    omega
  exact ⟨x,m,first,b⟩

theorem freq (h : Cycle G t C k) {e : Pair G} (a : e ∈ arcs t C) :
    (C.filter fun x => e ∈ pick t k x).card = k := by
  have cnt := h.count (fun f => if f = e then 1 else 0)
  simpa [a,sum_boole] using cnt

theorem joint (h : Cycle G t C k) {e f : Pair G} (a : e ∈ arcs t C) (ne : e ≠ f) :
    (C.filter fun x => e ∈ pick t k x ∧ f ∈ pick t k x).card ≤ k-1 := by
  obtain ⟨x,m,b,c⟩ := h.separate a ne
  have lt : (C.filter fun x => e ∈ pick t k x ∧ f ∈ pick t k x) ⊂
      (C.filter fun x => e ∈ pick t k x) := by
    refine ⟨fun y n => mem_filter.mpr ⟨(mem_filter.mp n).1,(mem_filter.mp n).2.1⟩,?_⟩
    exact fun sub => c (mem_filter.mp (sub (mem_filter.mpr ⟨m,b⟩))).2.2
  have bound := card_lt_card lt
  rw [h.freq a] at bound
  omega

theorem internal (h : Cycle G t C k) :
    (∑ x ∈ C, conflicts G (pick t k x)) ≤ (k-1)*conflicts G (arcs t C) := by
  let E := arcs t C
  let O := (E ×ˢ E).filter fun r => Opposite G r.1 r.2
  let present (x : Fin G.n) (r : Pair G × Pair G) :=
    r.1 ∈ pick t k x ∧ r.2 ∈ pick t k x
  have eq (x) (m : x ∈ C) : conflicts G (pick t k x) =
      ∑ r ∈ O, if present x r then (1 : ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]
    unfold conflicts
    apply congrArg card
    ext r
    simp only [O,present,mem_filter,mem_product]
    exact ⟨fun a => ⟨⟨⟨h.sub m a.1.1,h.sub m a.1.2⟩,a.2⟩,a.1⟩,fun a => ⟨a.2,a.1.2⟩⟩
  have bound (r) (m : r ∈ O) :
      (∑ x ∈ C, if present x r then (1 : ℕ) else 0) ≤ k-1 := by
    rw [sum_boole,Nat.cast_id]
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact h.joint (mem_product.mp a).1 (fun eq => b.1.1 (congrArg Prod.fst eq))
  rw [sum_congr rfl eq,sum_comm]
  apply (sum_le_sum bound).trans
  rw [sum_const,smul_eq_mul,Nat.mul_comm]
  exact le_rfl

theorem samples (h : Cycle G t C k) : Samples G t C k (pick t k) :=
  ⟨h.valid,fun N => h.count (fun e => ∑ f ∈ N, charge G e f),h.internal⟩

#print axioms samples
end Cycle
end SevenColour.Packing
