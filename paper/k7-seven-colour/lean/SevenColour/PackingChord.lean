import SevenColour.PackingOrbit

namespace SevenColour.Packing
open C21 C21.Graph Function Finset
variable {G : Graph} {X S C D : Finset (Fin G.n)} {M : Finset (Pair G)}
  {t : Fin G.n → Fin G.n} {x y : Fin G.n}

theorem Optimal.prefix (p : Optimal G X M S t) (sub : C ⊆ S) (o : Orbit t C) (m : x ∈ C)
    {i : ℕ} (le : i < C.card) :
    (run t (t x) i).card = i ∧ x ∉ run t (t x) i ∧ run t (t x) i ⊆ C := by
  have tour := (p.perm.tour sub o m).1
  have eq : (run t x (1+(C.card-1))).card = 1+(C.card-1) := by
    rw [show 1+(C.card-1) = C.card by omega,tour]
  obtain ⟨_,sz,dis⟩ := run_exact eq
  change (run t (t x) (C.card-1)).card = _ at sz
  rw [show C.card-1 = i+(C.card-1-i) by omega] at sz
  refine ⟨(run_exact sz).1,?_,?_⟩
  · intro a
    obtain ⟨j,h,b⟩ := in_run.mp a
    exact disjoint_left.mp dis (in_run.mpr ⟨0,by decide,rfl⟩) (in_run.mpr ⟨j,by omega,b⟩)
  intro v a
  obtain ⟨j,_,rfl⟩ := in_run.mp a
  exact o.closed.iter (o.closed x m) j

theorem Optimal.expose (p : Optimal G X M S t) (sub : C ⊆ S) (o : Orbit t C) (m : x ∈ C) :
    Matched G (C.erase x) := by
  have odd := (p.odd sub o).1
  obtain ⟨size,out,inc⟩ := p.prefix sub o m (i := 2*(C.card/2)) (by omega)
  have eq : run t (t x) (2*(C.card/2)) = C.erase x := by
    apply eq_of_subset_of_card_le (fun v a => mem_erase.mpr ⟨ne_of_mem_of_not_mem a out,inc a⟩)
    rw [size,card_erase_of_mem m]
    omega
  rw [← eq]
  exact p.perm.match_run (p.perm.next (sub m)) _ size

theorem Optimal.same_orbit (p : Optimal G X M S t) (sub : C ⊆ S) (o : Orbit t C)
    (m : x ∈ C) (n : y ∈ S) (low : Low G x y) : y ∈ C := by
  obtain ⟨D,r,l,d⟩ := p.perm.orbit n
  by_contra out
  have sep := o.disjoint d (fun eq => out (eq.symm ▸ l))
  have dis := sep.mono (erase_subset x C) (erase_subset y D)
  have matchRest := (p.expose sub o m).union (p.expose r d l) dis
  have clear : Disjoint ({x,y} : Finset _) (C.erase x ∪ D.erase y) := by
    apply disjoint_left.mpr
    intro v a b
    rw [mem_insert,mem_singleton] at a
    rcases a with rfl | rfl
    · exact (mem_union.mp b).elim (fun a => (mem_erase.mp a).1 rfl)
        (fun a => disjoint_left.mp sep m (mem_erase.mp a).2)
    exact (mem_union.mp b).elim (fun a => out (mem_erase.mp a).2)
      (fun a => (mem_erase.mp a).1 rfl)
  have eq : ({x,y} : Finset _) ∪ (C.erase x ∪ D.erase y) = C ∪ D := by
    ext v
    simp only [mem_union,mem_insert,mem_singleton,mem_erase]
    by_cases a : v = x
    · simp [a,m]
    by_cases b : v = y
    · simp [b,l]
    simp [a,b]
  have cl : Closed t (C ∪ D) :=
    fun v a => mem_union.mpr ((mem_union.mp a).imp (o.closed v) (d.closed v))
  have matched := (Matched.pair low).union matchRest clear
  rw [eq] at matched
  exact p.forbid (union_subset sub r) (o.ne.mono subset_union_left) matched
    (p.perm.remove (union_subset sub r) cl)

theorem Optimal.skip (p : Optimal G X M S t) (sub : C ⊆ S) (o : Orbit t C)
    (m : x ∈ C) {k : ℕ} (lt : 2*k < C.card)
    (low : Low G x (t^[2*k] (t x))) : k = 0 := by
  by_contra pos
  obtain ⟨size,out,inc⟩ := p.prefix sub o m lt
  let U := run t (t x) (2*k)
  let f := fun z => if z = x then t^[2*k] (t x) else t z
  have ne : U.Nonempty := card_pos.mp (show 0 < (run t (t x) (2*k)).card by omega)
  apply p.forbid (inc.trans sub) ne (p.perm.match_run (p.perm.next (sub m)) k size) (f := f)
  constructor
  · intro v a
    by_cases eq : v = x
    · subst v
      simpa [f] using low
    simpa [f,eq] using p.perm.edge _ (mem_sdiff.mp a).1
  apply Eq.symm
  apply eq_of_subset_of_card_le _ card_image_le
  intro v a
  obtain ⟨mv,vn⟩ := mem_sdiff.mp a
  obtain ⟨u,mu,rfl⟩ := mem_image.mp (show v ∈ S.image t by rw [p.perm.image]; exact mv)
  by_cases h : u ∈ U
  · obtain ⟨j,b,rfl⟩ := in_run.mp h
    have eq : j.succ = 2*k := by
      by_contra n
      exact vn (in_run.mpr ⟨j.succ,by omega,iterate_succ_apply' t _ _⟩)
    exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨sub m,out⟩,by simp [f,← eq,iterate_succ_apply']⟩
  have ux : u ≠ x := by
    rintro rfl
    exact vn (in_run.mpr ⟨0,by omega,rfl⟩)
  exact mem_image.mpr ⟨u,mem_sdiff.mpr ⟨mu,h⟩,if_neg ux⟩

theorem Optimal.chordless (p : Optimal G X M S t) (m : x ∈ S) (n : y ∈ S)
    (low : Low G x y) : t x = y ∨ t y = x := by
  obtain ⟨C,sub,a,o⟩ := p.perm.orbit m
  have b := p.same_orbit sub o a n low
  obtain ⟨tour,back⟩ := p.perm.tour sub o a
  obtain ⟨i,l,eq⟩ := in_run.mp (show y ∈ run t x C.card by rw [tour]; exact b)
  have nz : i ≠ 0 := by
    rintro rfl
    exact low.1.ne eq
  have odd := (p.odd sub o).1
  by_cases h : i = 2*(i/2)+1
  · have e : t^[2*(i/2)] (t x) = y := (iterate_succ_apply t _ _).symm.trans
      (by rw [show (2*(i/2)).succ = i from h.symm]; exact eq)
    have q := p.skip sub o a (k := i/2) (by omega) (by rw [e]; exact low)
    rw [q] at e
    exact Or.inl e
  let j := C.card - i
  have diff : j = 2*(j/2)+1 := by unfold j; omega
  have e : t^[2*(j/2)] (t y) = x := by
    rw [← iterate_succ_apply t,show (2*(j/2)).succ = j from diff.symm,← eq,
      ← iterate_add_apply,show j+i = C.card by unfold j; omega,back]
  have q := p.skip sub o b (k := j/2) (by unfold j; omega) (by rw [e]; exact low_symm low)
  rw [q] at e
  exact Or.inr e

theorem Optimal.no_two (p : Optimal G X M S t) (m : x ∈ S) : t (t x) ≠ x := by
  intro eq
  have sub : ({x,t x} : Finset _) ⊆ S := by
    intro v a
    rcases mem_insert.mp a with rfl | b
    · exact m
    exact (mem_singleton.mp b).symm ▸ p.perm.next m
  apply p.forbid sub (insert_nonempty _ _) (Matched.pair (p.perm.edge _ m))
  apply p.perm.remove sub
  intro v a
  rcases mem_insert.mp a with rfl | b
  · exact mem_insert_of_mem (mem_singleton_self _)
  rw [mem_singleton.mp b,eq]
  exact mem_insert_self _ _

#print axioms Optimal.chordless
end SevenColour.Packing
