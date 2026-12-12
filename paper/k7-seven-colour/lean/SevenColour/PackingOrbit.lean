import SevenColour.PackingOptimal

namespace SevenColour.Packing
open C21 C21.Graph Finset Function
open scoped Classical
variable {G : Graph} {S U V C : Finset (Fin G.n)} {t : Fin G.n → Fin G.n}

def Closed {n : ℕ} (t : Fin n → Fin n) (U : Finset (Fin n)) :=
  ∀ x ∈ U, t x ∈ U

structure Orbit {n : ℕ} (t : Fin n → Fin n) (C : Finset (Fin n)) : Prop where
  ne : C.Nonempty
  closed : Closed t C
  least : ∀ A ⊆ C, A.Nonempty → Closed t A → A = C

theorem Permutes.restrict (p : Permutes G S t) (sub : U ⊆ S) (cl : Closed t U) :
    Permutes G U t := by
  refine ⟨fun _ m => p.edge _ (sub m),eq_of_subset_of_card_le ?_ ?_⟩
  · intro v m
    obtain ⟨x,a,rfl⟩ := mem_image.mp m
    exact cl x a
  rw [card_image_of_injOn (p.inj.mono sub)]

theorem Permutes.remove (p : Permutes G S t) (sub : U ⊆ S) (cl : Closed t U) :
    Permutes G (S \ U) t := by
  apply p.restrict sdiff_subset
  intro x m
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  refine mem_sdiff.mpr ⟨p.next a,?_⟩
  intro c
  have h : t x ∈ U.image t := by rw [(p.restrict sub cl).image]; exact c
  obtain ⟨y,n,e⟩ := mem_image.mp h
  exact b (p.inj (sub n) a e ▸ n)

theorem Permutes.orbit (p : Permutes G S t) {u} (m : u ∈ S) :
    ∃ C ⊆ S, u ∈ C ∧ Orbit t C := by
  let P := S.powerset.filter fun A => u ∈ A ∧ Closed t A
  have init : S ∈ P := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),m,fun _ a => p.next a⟩
  obtain ⟨C,h,small⟩ := P.exists_min_image card ⟨S,init⟩
  obtain ⟨a,b,c⟩ := mem_filter.mp h
  have sub := mem_powerset.mp a
  refine ⟨C,sub,b,⟨u,b⟩,c,?_⟩
  intro A ac ne cl
  by_cases ua : u ∈ A
  · exact eq_of_subset_of_card_le ac (small _ (mem_filter.mpr
      ⟨mem_powerset.mpr (ac.trans sub),ua,cl⟩))
  have rest := (p.restrict sub c).remove ac cl
  have le := small (C \ A) (mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans sub),
    mem_sdiff.mpr ⟨b,ua⟩,fun _ a => rest.next a⟩)
  rw [card_sdiff ac] at le
  have pos := card_pos.mpr ne
  have bound := card_le_card ac
  omega

section
variable {n : ℕ} {f : Fin n → Fin n} {A B : Finset (Fin n)}

theorem Orbit.disjoint (a : Orbit f A) (b : Orbit f B) (ne : A ≠ B) : Disjoint A B := by
  apply disjoint_left.mpr
  intro x m l
  have inhabited : (A ∩ B).Nonempty := ⟨x,mem_inter.mpr ⟨m,l⟩⟩
  have cl : Closed f (A ∩ B) := by
    intro v h
    obtain ⟨i,j⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨a.closed _ i,b.closed _ j⟩
  exact ne ((a.least _ inter_subset_left inhabited cl).symm.trans
    (b.least _ inter_subset_right inhabited cl))

def run (f : Fin n → Fin n) (x : Fin n) (l : ℕ) :=
  (range l).image (fun i => f^[i] x)

theorem in_run {x y l} : y ∈ run f x l ↔ ∃ i < l, f^[i] x = y := by
  simp [run]

theorem run_split (f : Fin n → Fin n) (x : Fin n) (i j : ℕ) :
    run f x (i+j) = run f x i ∪ run f (f^[i] x) j := by
  ext v
  rw [mem_union,in_run,in_run,in_run]
  constructor
  · rintro ⟨a,b,rfl⟩
    by_cases lt : a < i
    · exact Or.inl ⟨a,lt,rfl⟩
    exact Or.inr ⟨a-i,by omega,by rw [← iterate_add_apply,Nat.sub_add_cancel (by omega)]⟩
  rintro (⟨a,b,rfl⟩ | ⟨a,b,rfl⟩)
  · exact ⟨a,by omega,rfl⟩
  exact ⟨a+i,by omega,iterate_add_apply _ _ _ _⟩

theorem run_card (f : Fin n → Fin n) (x : Fin n) (i : ℕ) : (run f x i).card ≤ i :=
  card_image_le.trans (card_range i).le

theorem run_exact {x i j} (len : (run f x (i+j)).card = i+j) :
    (run f x i).card = i ∧ (run f (f^[i] x) j).card = j ∧
    Disjoint (run f x i) (run f (f^[i] x) j) := by
  rw [run_split] at len
  have a := run_card f x i
  have b := run_card f (f^[i] x) j
  have c := card_union_le (run f x i) (run f (f^[i] x) j)
  exact ⟨by omega,by omega,card_union_eq_card_add_card.mp (by omega)⟩

theorem Closed.iter (cl : Closed f A) {x} (m : x ∈ A) (i : ℕ) : f^[i] x ∈ A := by
  induction i with
  | zero => exact m
  | succ i ih => rw [iterate_succ_apply']; exact cl _ ih
end

theorem Permutes.tour (p : Permutes G S t) (sub : C ⊆ S) (o : Orbit t C) {x} (m : x ∈ C) :
    run t x C.card = C ∧ t^[C.card] x = x := by
  have contained (i) : run t x i ⊆ C := by
    intro y a
    obtain ⟨j,_,rfl⟩ := in_run.mp a
    exact o.closed.iter m j
  let P := (range (C.card+1)).filter fun i => (run t x i).card = i
  have init : 0 ∈ P := by simp [P,run]
  obtain ⟨i,mi,maxi⟩ := P.exists_max_image id ⟨0,init⟩
  have size := (mem_filter.mp mi).2
  have hit : t^[i] x ∈ run t x i := by
    by_contra out
    have more : (run t x (i+1)).card = i+1 := by
      rw [run,range_add_one,image_insert]
      exact (card_insert_of_not_mem out).trans (congrArg Nat.succ size)
    have le := card_le_card (contained (i+1))
    rw [more] at le
    exact (Nat.not_succ_le_self i) (maxi (i+1) (mem_filter.mpr
      ⟨mem_range.mpr (by omega),more⟩))
  have cl : Closed t (run t x i) := by
    intro y a
    obtain ⟨j,l,rfl⟩ := in_run.mp a
    rw [← iterate_succ_apply' t j x]
    by_cases eq : j.succ = i
    · rwa [eq]
    exact in_run.mpr ⟨j+1,by omega,rfl⟩
  have full := o.least _ (contained i) ⟨_,hit⟩ cl
  have ci : C.card = i := by rw [← full]; exact size
  rw [ci]
  refine ⟨full,?_⟩
  obtain ⟨j,l,e⟩ := in_run.mp hit
  cases j with
  | zero => exact e.symm
  | succ j =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [iterate_succ_apply',iterate_succ_apply'] at e
    have same := p.inj (sub (o.closed.iter m j)) (sub (o.closed.iter m k)) e
    have inj : Set.InjOn (fun a => t^[a] x) (↑(range (k+1)) : Set ℕ) :=
      card_image_iff.mp (size.trans (card_range _).symm)
    have := inj (show j ∈ range (k+1) by simp; omega) (show k ∈ range (k+1) by simp) same
    omega

theorem Permutes.match_run (p : Permutes G S t) {x} (m : x ∈ S) (k : ℕ)
    (size : (run t x (2*k)).card = 2*k) : Matched G (run t x (2*k)) := by
  induction k generalizing x with
  | zero =>
    simp only [Nat.mul_zero,run,range_zero,image_empty]
    exact Matched.empty _
  | succ k ih =>
    rw [show 2*(k+1) = 2+2*k by omega] at size ⊢
    obtain ⟨_,len,d⟩ := run_exact size
    have eq : run t x 2 = {x,t x} := by
      ext v
      rw [in_run,mem_insert,mem_singleton]
      constructor
      · rintro ⟨i,a,rfl⟩
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact Or.inl rfl
        exact Or.inr rfl
      rintro (rfl | rfl)
      · exact ⟨0,by decide,rfl⟩
      exact ⟨1,by decide,rfl⟩
    rw [run_split]
    exact Matched.union (by rw [eq]; exact Matched.pair (p.edge _ m))
      (ih (p.next (p.next m)) len) d

variable {X : Finset (Fin G.n)} {M : Finset (Pair G)}

theorem Optimal.odd (p : Optimal G X M S t) (sub : C ⊆ S) (o : Orbit t C) :
    C.card = 2 * (C.card / 2) + 1 ∧ 1 ≤ C.card / 2 := by
  obtain ⟨x,m⟩ := o.ne
  obtain ⟨tour,back⟩ := p.perm.tour sub o m
  have notEven : C.card ≠ 2 * (C.card / 2) := by
    intro e
    rw [e] at tour
    have size := (congrArg card tour).trans e
    exact p.forbid sub o.ne (tour ▸ p.perm.match_run (sub m) _ size) (p.perm.remove sub o.closed)
  have one : C.card ≠ 1 := by
    intro a
    rw [a] at back
    exact (p.perm.edge x (sub m)).1.ne back.symm
  omega

#print axioms Optimal.odd
end SevenColour.Packing
