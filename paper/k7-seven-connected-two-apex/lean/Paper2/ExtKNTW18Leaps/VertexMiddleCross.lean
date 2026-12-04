module

public import Paper2.ExtKNTW18Leaps.NearRural
import Paper2.ExtKNTW18Leaps.MiddleStrip

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

/-- The two closed boundary arcs of a strip between ordinary bumps
are on the middle side of both extreme bumps. -/
theorem Leap.middle_closed_arcs_in_extreme_sides {k : ℕ} (L : Leap S k) (hk : 3 ≤ k)
    {r s : Fin (k+1)} (hr : 1 ≤ r) (hrs : r < s)
    {x : V}
    (hx : x ∈ ([L.right s] ++ S.Ω.intervalList (L.bump s).1.2.2.2 (L.bump r).1.2.2.2 ++
        [L.right r]) ++ ([L.left r] ++ S.Ω.intervalList (L.bump r).1.2.2.1 (L.bump s).1.2.2.1 ++ [L.left s])) :
    x ∈ closedSocietyInterval S.Ω (L.left 1) (L.right 1) ∧
      x ∈ closedSocietyInterval S.Ω (L.right (Fin.last k)) (L.left (Fin.last k)) := by
  have one : (1 : Fin (k+1)).val = 1 := by
    change 1 % (k+1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₁ : (0 : Fin (k+1)) < 1 := by
    change 0 < (1 : Fin (k+1)).val
    rw [one]
    decide
  have hr₀ := (h₁.trans_le hr).ne'
  have hco := L.ordinary_nested_feet hr₀ hrs
  have hls : L.left s ∈ S.Ω.interval (L.left r) (L.right r) :=
    S.Ω.mem_interval_of_lt hco (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
  have hrs' : L.right s ∈ S.Ω.interval (L.left r) (L.right r) :=
    S.Ω.mem_interval_of_lt hco (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
  have hlr : L.left r ∈ S.Ω.interval (L.right s) (L.left s) :=
    S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt hco (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by simp))
  have hrr : L.right r ∈ S.Ω.interval (L.right s) (L.left s) :=
    S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_of_lt hco (i₁ := 1) (i₂ := 2) (i₃ := 3)
      (by decide) (by decide) (by simp))
  have hlocal : x ∈ closedSocietyInterval S.Ω (L.left r) (L.right r) ∧
      x ∈ closedSocietyInterval S.Ω (L.right s) (L.left s) := by
    simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with ((rfl | hl) | rfl) | ((rfl | hu) | rfl)
    · exact ⟨Or.inr hrs', Or.inl (Or.inl rfl)⟩
    · have hn : L.right s ≠ L.right r := fun e => hrs'.1.2 (Or.inr e)
      have h := (S.Ω.mem_intervalList_iff _ _ hn _).mp hl
      exact ⟨Or.inr (S.Ω.interval_subset_interval_right hrs' h),
        Or.inr (S.Ω.interval_subset_interval_left hrr h)⟩
    · exact ⟨Or.inl (Or.inr rfl), Or.inr hrr⟩
    · exact ⟨Or.inl (Or.inl rfl), Or.inr hlr⟩
    · have hn : L.left r ≠ L.left s := fun e => hls.1.2 (Or.inl e.symm)
      have h := (S.Ω.mem_intervalList_iff _ _ hn _).mp hu
      exact ⟨Or.inr (S.Ω.interval_subset_interval_left hls h),
        Or.inr (S.Ω.interval_subset_interval_right hlr h)⟩
    · exact ⟨Or.inr hls, Or.inl (Or.inr rfl)⟩
  constructor
  · rcases hr.eq_or_lt with he | hlt
    · exact he.symm ▸ hlocal.1
    have ho := L.ordinary_nested_feet h₁.ne' hlt
    have hrl : L.left r ∈ S.Ω.interval (L.left 1) (L.right r) :=
      S.Ω.mem_interval_of_lt ho (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)
    have hrl' : L.left r ∈ S.Ω.interval (L.left 1) (L.right 1) :=
      S.Ω.mem_interval_of_lt ho (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
    have hrr' : L.right r ∈ S.Ω.interval (L.left 1) (L.right 1) :=
      S.Ω.mem_interval_of_lt ho (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
    rcases hlocal.1 with (rfl | rfl) | h
    · exact Or.inr hrl'
    · exact Or.inr hrr'
    · exact Or.inr (S.Ω.interval_subset_interval_left hrr'
        (S.Ω.interval_subset_interval_right hrl h))
  · rcases (Fin.le_last s).eq_or_lt with he | hlt
    · exact he ▸ hlocal.2
    have ho := L.ordinary_nested_feet ((h₁.trans_le hr).trans hrs).ne' hlt
    have hsl : L.left s ∈ S.Ω.interval (L.right (Fin.last k)) (L.left (Fin.last k)) :=
      S.Ω.mem_interval_rotate_right
        (S.Ω.mem_interval_of_lt ho (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp))
    have hsr : L.right s ∈ S.Ω.interval (L.right (Fin.last k)) (L.left (Fin.last k)) :=
      S.Ω.mem_interval_rotate_left
        (S.Ω.mem_interval_of_lt ho (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp))
    have hsr' : L.right s ∈ S.Ω.interval (L.right (Fin.last k)) (L.left s) :=
      S.Ω.mem_interval_rotate_left
        (S.Ω.mem_interval_of_lt ho (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp))
    rcases hlocal.2 with (rfl | rfl) | h
    · exact Or.inr hsr
    · exact Or.inr hsl
    · exact Or.inr (S.Ω.interval_subset_interval_left hsl (S.Ω.interval_subset_interval_right hsr' h))

/-- Coterminal cross arms in a middle strip avoid the crossing bump if
deleting the chosen crossing vertex leaves no jumps. -/
theorem Leap.coterminal_middle_cross_disjoint_after_deletion {k : ℕ} (L : Leap S k)
    (hk : 3 ≤ k) {v : V} (hv : v ∈ V(L.path 0)) (hj : L.NoJumpAfterDeleting v)
    {r s : Fin (k+1)} (hr : 1 ≤ r) (hrs : r < s)
    {P Q : Graph V E} {a b c d : V} (hP : IsBump S P a c) (hQ : IsBump S Q b d)
    (hord : S.Ω.IsClockwiseSeq [a,b,c,d])
    (hvP : v ∉ V(P)) (hvQ : v ∉ V(Q))
    (hcoP : ∀ i, i ≠ 0 → IsCoterminalOn (L.path i) P (L.left i) (L.right i) a c)
    (hcoQ : ∀ i, i ≠ 0 → IsCoterminalOn (L.path i) Q (L.left i) (L.right i) b d)
    (hsides : [a,b,c,d].Sublist
      (([L.right s] ++ S.Ω.intervalList (L.bump s).1.2.2.2 (L.bump r).1.2.2.2 ++ [L.right r]) ++
        ([L.left r] ++ S.Ω.intervalList (L.bump r).1.2.2.1 (L.bump s).1.2.2.1 ++ [L.left s]))) :
    Disjoint V(P) V(L.path 0) ∧ Disjoint V(Q) V(L.path 0) := by
  have feet {x : V} (hx : x ∈ ({a,b,c,d} : Set V)) :
      x ∈ closedSocietyInterval S.Ω (L.left 1) (L.right 1) ∧
        x ∈ closedSocietyInterval S.Ω (L.right (Fin.last k)) (L.left (Fin.last k)) :=
    L.middle_closed_arcs_in_extreme_sides hk hr hrs
      (hsides.subset (by rcases hx with rfl | rfl | rfl | rfl <;> simp))
  have h₁ : (1 : Fin (k+1)) ≠ 0 := by
    intro h
    have hval := congrArg Fin.val h
    change 1 % (k+1) = 0 at hval
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    exact (by decide : (1 : ℕ) ≠ 0) hval
  have hk₀ : Fin.last k ≠ 0 := fun h => by have e := congrArg Fin.val h; change k = 0 at e; omega
  have from_left := coterminal_cross_access_in_closed_side
    (L.bump 1) hP hQ (hcoP 1 h₁) (hcoQ 1 h₁) hord (fun _ h => (feet h).1)
  have kB := L.bump (Fin.last k)
  have kB' : IsBump S (L.path (Fin.last k)) (L.right (Fin.last k)) (L.left (Fin.last k)) :=
    ⟨Society.IsOmegaPathWithEnds.symm S kB.1,kB.2.trans (pair_comm _ _).subset⟩
  have switch {B R : Graph V E} {p q x y : V}
      (h : IsCoterminalOn B R p q x y) : IsCoterminalOn B R q p x y := by
    rcases h with h | ⟨K,m,n,hK,hn,hn',hKR,hKV⟩
    · exact Or.inl h
    · exact Or.inr ⟨K,m,n,hK,hn.symm,hn',hKR,hKV⟩
  have from_right := coterminal_cross_access_in_closed_side
    kB' hP hQ (switch (hcoP _ hk₀)) (switch (hcoQ _ hk₀)) hord (fun _ h => (feet h).2)
  have avoid (T : Graph V E) (hT : T ∈ ({P,Q} : Set (Graph V E))) (hvT : v ∉ V(T)) :
      Disjoint V(T) V(L.path 0) := by
    apply L.crossing_disjoint_of_middle_access_after_deletion hk hv hj hvT
    intro x hx hx₀
    exact ⟨from_left T hT x hx (disjoint_left.mp (L.disjoint h₁.symm) hx₀),
      from_right T hT x hx (disjoint_left.mp (L.disjoint hk₀.symm) hx₀)⟩
  exact ⟨avoid P (Or.inl rfl) hvP, avoid Q (Or.inr rfl) hvQ⟩

/-- Replace the two endpoint pairs of a clockwise sequence by sublists
of their closed boundary arcs. -/
theorem clockwise_refine_middle_closed_arcs (Ω : CyclicPerm V)
    {A B C U W : List V} {l r p q : V}
    (hl : l ∈ Ω.bar) (hr : r ∈ Ω.bar) (hp : p ∈ Ω.bar) (hq : q ∈ Ω.bar)
    (hbase : Ω.IsClockwiseSeq (A ++ [l,r] ++ B ++ [p,q] ++ C))
    (hU : U.Sublist ([l] ++ Ω.intervalList hl hr ++ [r]))
    (hW : W.Sublist ([p] ++ Ω.intervalList hp hq ++ [q])) :
    Ω.IsClockwiseSeq (A ++ U ++ B ++ W ++ C) := by
  have h₁ := clockwise_refine_interval_between Ω (A := A) (B := B ++ [p,q] ++ C) hl hr
    (by simpa only [List.append_assoc] using hbase)
  have h₂ : Ω.IsClockwiseSeq (A ++ U ++ B ++ [p,q] ++ C) := by
    apply h₁.sublist
    simpa only [List.append_assoc] using (((List.Sublist.refl A).append hU).append
      (List.Sublist.refl (B ++ [p,q] ++ C)))
  have h₃ := clockwise_refine_interval_between Ω (A := A ++ U ++ B) (B := C) hp hq h₂
  apply h₃.sublist
  simpa only [List.append_assoc] using
    (((List.Sublist.refl (A ++ U ++ B)).append hW).append (List.Sublist.refl C))

/-- A middle cross with feet on both arcs gives an obstruction with one
ordinary bump outside its strip. -/
theorem Leap.obstruction_of_mixed_middle_cross_of_upper_first (L : Leap S 5)
    {P Q : Graph V E} {a b c d : V} {U W : List V}
    (he' : [a,b,c,d] = U ++ W) (hU : U ≠ []) (hW : W ≠ [])
    (horder : S.Ω.IsClockwiseSeq ([L.left 0,L.left 1] ++ U ++ [L.right 0] ++ W ++ [L.right 1]))
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hP₀ : Disjoint V(P) V(L.path 0)) (hQ₀ : Disjoint V(Q) V(L.path 0))
    (hP₁ : Disjoint V(P) V(L.path 1)) (hQ₁ : Disjoint V(Q) V(L.path 1)) :
    HasSocietyObstruction S := by
  have rev {P : Graph V E} {x y : V} (h : IsBump S P x y) : IsBump S P y x :=
    ⟨Society.IsOmegaPathWithEnds.symm S h.1,h.2.trans (pair_comm _ _).subset⟩
  rcases U with _ | ⟨u₁,U⟩
  · exact (hU rfl).elim
  rcases U with _ | ⟨u₂,U⟩
  · obtain ⟨rfl,rfl⟩ := List.cons.inj (by simpa only [List.cons_append,List.nil_append] using he')
    have order : S.Ω.IsClockwiseSeq [L.flip.left 0,b,c,d,L.flip.left 5,L.flip.right 0,L.flip.right 5,a] :=
      (show S.Ω.IsClockwiseSeq ([L.left 0,L.left 1,a] ++ [L.right 0,b,c,d,L.right 1]) from horder).append_comm
    exact Or.inr (Or.inr (Or.inl (L.flip.gridlet_of_cross_before_inside_bump (i := 5) (by decide)
      hQ (rev hP) hPQ.symm hQ₀ hP₀ hQ₁ hP₁ order)))
  rcases U with _ | ⟨u₃,U⟩
  · have e : a = u₁ ∧ b = u₂ ∧ [c,d] = W := by
      simpa only [List.cons_append,List.nil_append,List.cons.injEq] using he'
    rcases e with ⟨rfl,rfl,rfl⟩
    have order : S.Ω.IsClockwiseSeq [L.left 0,a,b,L.right 0,c,d] := horder.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    refine Or.inr (Or.inl ⟨![L.left 0,a,b],![L.right 0,c,d],![L.path 0,P,Q],order,?_,?_⟩)
    · intro i
      fin_cases i <;> first | exact L.bump 0 | exact hP | exact hQ
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact (hij rfl).elim | exact hPQ | exact hPQ.symm
        | exact hP₀ | exact hP₀.symm | exact hQ₀ | exact hQ₀.symm
  rcases U with _ | ⟨u₄,U⟩
  · have e : a = u₁ ∧ b = u₂ ∧ c = u₃ ∧ [d] = W := by
      simpa only [List.cons_append,List.nil_append,List.cons.injEq] using he'
    rcases e with ⟨rfl,rfl,rfl,rfl⟩
    exact Or.inr (Or.inr (Or.inl (L.gridlet_of_cross_with_three_feet_on_one_side (i := 1) (by decide)
      hP hQ hPQ hP₀ hQ₀ hP₁ hQ₁ horder)))
  · simp only [List.cons_append,List.cons.injEq,List.nil_eq,List.append_eq_nil_iff] at he'
    exact (hW he'.2.2.2.2.2).elim

theorem Leap.obstruction_of_mixed_middle_cross (L : Leap S 5)
    {P Q : Graph V E} {a b c d : V} {U W : List V}
    (he : [a,b,c,d] = W ++ U) (hU : U ≠ []) (hW : W ≠ [])
    (horder : S.Ω.IsClockwiseSeq ([L.left 0,L.left 1] ++ U ++ [L.right 0] ++ W ++ [L.right 1]))
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hP₀ : Disjoint V(P) V(L.path 0)) (hQ₀ : Disjoint V(Q) V(L.path 0))
    (hP₁ : Disjoint V(P) V(L.path 1)) (hQ₁ : Disjoint V(Q) V(L.path 1)) :
    HasSocietyObstruction S := by
  have rev {P : Graph V E} {x y : V} (h : IsBump S P x y) : IsBump S P y x :=
    ⟨Society.IsOmegaPathWithEnds.symm S h.1,h.2.trans (pair_comm _ _).subset⟩
  have close {P Q : Graph V E} {a b c d : V} (he' : [a,b,c,d] = U ++ W)
      (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
      (hP₀ : Disjoint V(P) V(L.path 0)) (hQ₀ : Disjoint V(Q) V(L.path 0))
      (hP₁ : Disjoint V(P) V(L.path 1)) (hQ₁ : Disjoint V(Q) V(L.path 1)) :
      HasSocietyObstruction S :=
    L.obstruction_of_mixed_middle_cross_of_upper_first he' hU hW horder hP hQ hPQ hP₀ hQ₀ hP₁ hQ₁
  rcases W with _ | ⟨w₁,W⟩
  · exact (hW rfl).elim
  rcases W with _ | ⟨w₂,W⟩
  · obtain ⟨rfl,rfl⟩ := List.cons.inj (by simpa only [List.cons_append,List.nil_append] using he)
    exact close rfl hQ (rev hP) hPQ.symm hQ₀ hP₀ hQ₁ hP₁
  rcases W with _ | ⟨w₃,W⟩
  · have e : a = w₁ ∧ b = w₂ ∧ [c,d] = U := by
      simpa only [List.cons_append,List.nil_append,List.cons.injEq] using he
    rcases e with ⟨rfl,rfl,rfl⟩
    exact close rfl (rev hP) (rev hQ) hPQ hP₀ hQ₀ hP₁ hQ₁
  rcases W with _ | ⟨w₄,W⟩
  · have e : a = w₁ ∧ b = w₂ ∧ c = w₃ ∧ [d] = U := by
      simpa only [List.cons_append,List.nil_append,List.cons.injEq] using he
    rcases e with ⟨rfl,rfl,rfl,rfl⟩
    exact close rfl (rev hQ) hP hPQ.symm hQ₀ hP₀ hQ₁ hP₁
  · simp only [List.cons_append,List.cons.injEq,List.nil_eq,List.append_eq_nil_iff] at he
    exact (hU he.2.2.2.2.2).elim

/-- A coterminal middle-strip cross avoiding the crossing bump gives an
obstruction using the ordinary bumps that do not border its strip. -/
theorem Leap.obstruction_of_middle_cross_avoiding_nonborder_bumps (L : Leap S 5)
    {r s : Fin 6} (hr : 1 ≤ r) (hs : s.val = r.val + 1)
    {P Q : Graph V E} {a b c d : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hP₀ : Disjoint V(P) V(L.path 0)) (hQ₀ : Disjoint V(Q) V(L.path 0))
    (hPo : ∀ i, i ≠ r → i ≠ s → Disjoint V(P) V(L.path i))
    (hQo : ∀ i, i ≠ r → i ≠ s → Disjoint V(Q) V(L.path i))
    (hsides : [a,b,c,d].Sublist
      (([L.right s] ++ S.Ω.intervalList (L.bump s).1.2.2.2 (L.bump r).1.2.2.2 ++ [L.right r]) ++
        ([L.left r] ++ S.Ω.intervalList (L.bump r).1.2.2.1 (L.bump s).1.2.2.1 ++ [L.left s]))) :
    HasSocietyObstruction S := by
  obtain ⟨W,U,he,hW,hU⟩ := List.sublist_append_iff.mp hsides
  have base : S.Ω.IsClockwiseSeq
      [L.left 0,L.left 1,L.left 2,L.left 3,L.left 4,L.left 5,
        L.right 0,L.right 5,L.right 4,L.right 3,L.right 2,L.right 1] := L.clockwise
  have refine_arcs {A B C : List V}
      (h : S.Ω.IsClockwiseSeq (A ++ [L.left r,L.left s] ++ B ++ [L.right s,L.right r] ++ C)) :
      S.Ω.IsClockwiseSeq (A ++ U ++ B ++ W ++ C) :=
    clockwise_refine_middle_closed_arcs S.Ω (L.bump r).1.2.2.1 (L.bump s).1.2.2.1
      (L.bump s).1.2.2.2 (L.bump r).1.2.2.2 h hU hW
  have mixed_order {A B C : List V}
      (h : S.Ω.IsClockwiseSeq (A ++ U ++ B ++ W ++ C))
      (hA : [L.left 0,L.left 1].Sublist A) (hB : [L.right 0].Sublist B)
      (hC : [L.right 1].Sublist C) :
      S.Ω.IsClockwiseSeq ([L.left 0,L.left 1] ++ U ++ [L.right 0] ++ W ++ [L.right 1]) :=
    h.sublist ((((hA.append (List.Sublist.refl U)).append hB).append (List.Sublist.refl W)).append hC)
  have after_two {A B C : List V}
      (h : S.Ω.IsClockwiseSeq (A ++ U ++ B ++ W ++ C))
      (hA : [L.left 0,L.left 1,L.left 2].Sublist A)
      (hB : [L.right 0].Sublist B) (hC : [L.right 2,L.right 1].Sublist C)
      (hP₁ : Disjoint V(P) V(L.path 1)) (hQ₁ : Disjoint V(Q) V(L.path 1))
      (hP₂ : Disjoint V(P) V(L.path 2)) (hQ₂ : Disjoint V(Q) V(L.path 2)) :
      HasSocietyObstruction S := by
    have h' : S.Ω.IsClockwiseSeq ([L.left 0,L.left 1,L.left 2] ++ U ++ [L.right 0] ++ W ++
        [L.right 2,L.right 1]) :=
      h.sublist ((((hA.append (List.Sublist.refl U)).append hB).append (List.Sublist.refl W)).append hC)
    by_cases hw : W = []
    · have hu : U = [a,b,c,d] := by simpa only [hw,List.nil_append] using he.symm
      have hbare : S.Ω.IsClockwiseSeq [L.left 0,L.left 1,L.left 2,a,b,c,d,L.right 0,L.right 2,L.right 1] := by
        simpa only [hu,hw,List.append_nil,List.cons_append,List.nil_append] using h'
      exact Or.inr (Or.inr (Or.inr (L.separated_doublecross_of_cross_after_two_bumps
        (i := 1) (j := 2) (by decide) (by decide) (by decide) hP hQ hPQ hP₀ hQ₀ hP₁ hQ₁ hP₂ hQ₂ hbare)))
    by_cases hu : U = []
    · have hw' : W = [a,b,c,d] := by simpa only [hu,List.append_nil] using he.symm
      have hbare : S.Ω.IsClockwiseSeq ([L.left 0,L.left 1,L.left 2] ++
          [L.right 0,a,b,c,d,L.right 2,L.right 1]) := by
        simpa only [hu,hw',List.append_nil,List.cons_append,List.nil_append] using h'
      have ho : S.Ω.IsClockwiseSeq [L.flip.left 0,a,b,c,d,L.flip.left 4,L.flip.left 5,
          L.flip.right 0,L.flip.right 5,L.flip.right 4] := hbare.append_comm
      exact Or.inr (Or.inr (Or.inr (L.flip.separated_doublecross_of_cross_before_two_bumps
        (i := 5) (j := 4) (by decide) (by decide) (by decide) hP hQ hPQ hP₀ hQ₀ hP₁ hQ₁ hP₂ hQ₂ ho)))
    exact L.obstruction_of_mixed_middle_cross he hu hw
      (mixed_order h ((List.prefix_append [L.left 0,L.left 1] [L.left 2]).sublist.trans hA) hB
        ((List.suffix_append [L.right 2] [L.right 1]).sublist.trans hC))
      hP hQ hPQ hP₀ hQ₀ hP₁ hQ₁
  fin_cases r
  · exact (by decide : ¬ (1 : Fin 6) ≤ 0) hr |>.elim
  · have e : s = 2 := Fin.ext hs
    subst s
    have h := refine_arcs (A := [L.left 0])
      (B := [L.left 3,L.left 4,L.left 5,L.right 0,L.right 5,L.right 4,L.right 3]) (C := []) base
    have h' : S.Ω.IsClockwiseSeq (([L.left 0] ++ U ++
        [L.left 3,L.left 4,L.left 5,L.right 0,L.right 5,L.right 4]) ++ ([L.right 3] ++ W)) := by
      simpa only [List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using h
    have hView : S.Ω.IsClockwiseSeq (L.right 3 :: ((W ++ [L.left 0] ++ U) ++ [L.left 3])) := by
      apply h'.append_comm.sublist
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        (((List.Sublist.refl ([L.right 3] ++ W)).append (List.Sublist.refl [L.left 0])).append
          ((List.Sublist.refl U).append (List.prefix_append [L.left 3]
            [L.left 4,L.left 5,L.right 0,L.right 5,L.right 4]).sublist))
    have hwide := sublist_intervalList_of_clockwise (L.bump 3).1.2.2.2 (L.bump 3).1.2.2.1
      (L.bump 3).1.2.1.symm hView
    have hs' : [a,b,c,d].Sublist (S.Ω.intervalList (L.bump 3).1.2.2.2 (L.bump 3).1.2.2.1) := by
      rw [he]
      simpa only [List.append_nil] using (((List.Sublist.refl W).append (List.nil_sublist [L.left 0])).append
        (List.Sublist.refl U) |>.trans hwide)
    let f : Fin 4 → Fin 6 := ![0,3,4,5]
    obtain ⟨M,hM⟩ := L.restrict f (by decide) rfl
    have hD {R : Graph V E} (hR : ∀ i, i ≠ 1 → i ≠ 2 → Disjoint V(R) V(L.path i))
        (i : Fin 4) : Disjoint V(R) V(M.path i) := (hM i).1.symm ▸ hR _ (by fin_cases i <;> decide)
      (by fin_cases i <;> decide)
    apply M.obstruction_of_disjoint_exterior_cross (by decide) hP hQ hPQ
      (hD hPo 0) (hD hQo 0) (fun i _ _ => hD hPo i) (fun i _ _ => hD hQo i)
    have hleft : M.left 1 = L.left 3 := (hM 1).2.1
    have hright : M.right 1 = L.right 3 := (hM 1).2.2
    have hi :
        S.Ω.intervalList (M.bump 1).1.2.2.2 (M.bump 1).1.2.2.1 =
          S.Ω.intervalList (L.bump 3).1.2.2.2 (L.bump 3).1.2.2.1 := by
      have same {p q z w : V} (hp : p ∈ S.Ω.bar) (hq : q ∈ S.Ω.bar)
          (hz : z ∈ S.Ω.bar) (hw : w ∈ S.Ω.bar) (h₁ : p = z) (h₂ : q = w) :
          S.Ω.intervalList hp hq = S.Ω.intervalList hz hw := by subst z w; rfl
      exact same _ _ _ _ hright hleft
    have hr' := ((List.Sublist.refl [M.right 1]).append (hi.symm ▸ hs')).append
      (List.Sublist.refl [M.left 1])
    exact ((List.suffix_append [M.right 1] [a,b,c,d]).sublist.trans
      (List.prefix_append _ [M.left 1]).sublist).trans hr'
  · have e : s = 3 := Fin.ext hs
    subst s
    have h := refine_arcs (A := [L.left 0,L.left 1])
      (B := [L.left 4,L.left 5,L.right 0,L.right 5,L.right 4]) (C := [L.right 1]) base
    by_cases hw : W = []
    · have hu : U = [a,b,c,d] := by simpa only [hw,List.nil_append] using he.symm
      rw [hu,hw] at h
      have ho : S.Ω.IsClockwiseSeq [L.left 0,a,b,c,d,L.left 4,L.left 5,L.right 0,L.right 5,L.right 4] :=
        h.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
      exact Or.inr (Or.inr (Or.inr (L.separated_doublecross_of_cross_before_two_bumps
        (i := 5) (j := 4) (by decide) (by decide) (by decide) hP hQ hPQ hP₀ hQ₀
        (hPo 5 (by decide) (by decide)) (hQo 5 (by decide) (by decide))
        (hPo 4 (by decide) (by decide)) (hQo 4 (by decide) (by decide)) ho)))
    by_cases hu : U = []
    · have hw' : W = [a,b,c,d] := by simpa only [hu,List.append_nil] using he.symm
      rw [hu,hw'] at h
      have ho : S.Ω.IsClockwiseSeq ([L.left 0,L.left 4,L.left 5] ++ [L.right 0,L.right 5,L.right 4,a,b,c,d]) :=
        h.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
      exact Or.inr (Or.inr (Or.inr (L.flip.separated_doublecross_of_cross_after_two_bumps
        (i := 1) (j := 2) (by decide) (by decide) (by decide) hP hQ hPQ hP₀ hQ₀
        (hPo 5 (by decide) (by decide)) (hQo 5 (by decide) (by decide))
        (hPo 4 (by decide) (by decide)) (hQo 4 (by decide) (by decide)) ho.append_comm)))
    exact L.obstruction_of_mixed_middle_cross he hu hw (mixed_order h (by simp) (by simp) (by simp))
      hP hQ hPQ hP₀ hQ₀ (hPo 1 (by decide) (by decide)) (hQo 1 (by decide) (by decide))
  · have e : s = 4 := Fin.ext hs
    subst s
    have h := refine_arcs (A := [L.left 0,L.left 1,L.left 2])
      (B := [L.left 5,L.right 0,L.right 5]) (C := [L.right 2,L.right 1]) base
    exact after_two h (by simp) (by simp) (by simp)
      (hPo 1 (by decide) (by decide)) (hQo 1 (by decide) (by decide))
      (hPo 2 (by decide) (by decide)) (hQo 2 (by decide) (by decide))
  · have e : s = 5 := Fin.ext hs
    subst s
    have h := refine_arcs (A := [L.left 0,L.left 1,L.left 2,L.left 3])
      (B := [L.right 0]) (C := [L.right 3,L.right 2,L.right 1]) base
    exact after_two h (by simp) (by simp)
      (by exact List.Sublist.cons _ (List.Sublist.refl _))
      (hPo 1 (by decide) (by decide)) (hQo 1 (by decide) (by decide))
      (hPo 2 (by decide) (by decide)) (hQo 2 (by decide) (by decide))
  · have hn := s.isLt
    change s.val = 6 at hs
    omega

/-- At most two contacts on each bordering bump can be compressed
without escaping the deleted graph. The resulting coterminal cross
contradicts the absence of a society obstruction. -/
theorem Leap.no_small_middle_rim_cross_after_deletion (L : Leap S 5)
    (hno : ¬ HasSocietyObstruction S)
    {v : V} (hv : v ∈ V(L.path 0)) (hj : L.NoJumpAfterDeleting v)
    {r s : Fin 6} (hr : 1 ≤ r) (hs : s.val = r.val + 1)
    {A B : List V}
    (hA : A.Sublist (S.Ω.intervalList (L.bump s).1.2.2.2 (L.bump r).1.2.2.2))
    (hB : B.Sublist (S.Ω.intervalList (L.bump r).1.2.2.1 (L.bump s).1.2.2.1))
    (C : RimCross (S.deleteBarVertex v).G
      ((pathWalkTS (L.bump s).1.1.symm).support ++ A ++ (pathWalkTS (L.bump r).1.1).support ++ B))
    (hC : ((pathWalkTS (L.bump s).1.1.symm).support ++ A ++
      (pathWalkTS (L.bump r).1.1).support ++ B).Nodup)
    (hbar : (V(C.P) ∪ V(C.Q)) ∩ S.Ω.bar ⊆ {x |
      x ∈ (pathWalkTS (L.bump s).1.1.symm).support ++ A ++ (pathWalkTS (L.bump r).1.1).support ++ B})
    (hPo : ∀ i, i ≠ 0 → i ≠ r → i ≠ s → Disjoint V(C.P) V(L.path i))
    (hQo : ∀ i, i ≠ 0 → i ≠ r → i ≠ s → Disjoint V(C.Q) V(L.path i))
    (hcr : ((V(C.P) ∪ V(C.Q)) ∩ V(L.path r)).ncard ≤ 2)
    (hcs : ((V(C.P) ∪ V(C.Q)) ∩ V(L.path s)).ncard ≤ 2) : False := by
  have hrs : r < s := by change r.val < s.val; omega
  have hr₀ : r ≠ 0 := ((show (0 : Fin 6) < 1 by decide).trans_le hr).ne'
  have hs₀ : s ≠ 0 := ((show (0 : Fin 6) < 1 by decide).trans_le (hr.trans hrs.le)).ne'
  have rev_bump {P : Graph V E} {a b : V} (h : IsBump S P a b) : IsBump S P b a :=
    ⟨Society.IsOmegaPathWithEnds.symm S h.1,h.2.trans (pair_comm _ _).subset⟩
  let C' : RimCross S.G ((pathWalkTS (L.bump s).1.1.symm).support ++ A ++
      (pathWalkTS (L.bump r).1.1).support ++ B) :=
    ⟨C.P,C.Q,C.a,C.b,C.c,C.d,C.pathP.mono (deleteVertices_le _ _),
      C.pathQ.mono (deleteVertices_le _ _),C.disjoint,C.ordered,C.cleanP,C.cleanQ⟩
  have hb₀ : S.Ω.IsClockwiseSeq [L.left r,L.left s,L.right s,L.right r] :=
    L.ordinary_nested_feet hr₀ hrs
  have hU := ((List.Sublist.refl [L.left r]).append hB).append (List.Sublist.refl [L.left s])
  have hW := ((List.Sublist.refl [L.right s]).append hA).append (List.Sublist.refl [L.right r])
  have hRing : S.Ω.IsClockwiseSeq ([L.left s,L.right s] ++ A ++ [L.right r,L.left r] ++ B) := by
    have hh := clockwise_refine_middle_closed_arcs S.Ω (A := []) (B := []) (C := [])
      (L.bump r).1.2.2.1 (L.bump s).1.2.2.1 (L.bump s).1.2.2.2 (L.bump r).1.2.2.2 hb₀ hU hW
    have hh' : S.Ω.IsClockwiseSeq (([L.left r] ++ B) ++ ([L.left s,L.right s] ++ A ++ [L.right r])) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using hh
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh'.append_comm
  obtain ⟨D,hDP,hDQ,hDc,hDPs,hDQs,hDPr,hDQr,hDV⟩ :=
    RimCross.lift_across_two_borders (L.bump s) (rev_bump (L.bump r))
      (pathWalkTS (L.bump s).1.1.symm) (pathWalkTS (L.bump r).1.1)
      (isSimple_pathWalkTS _) (isSimple_pathWalkTS _) (vertexSet_eq_support_pathWalkTS _)
      (vertexSet_eq_support_pathWalkTS _) (L.disjoint hrs.ne') hC C' hbar hcs hcr hRing
  have hDdelete : v ∉ V(D.P) ∪ V(D.Q) := by
    intro hx
    rcases hDV hx with ((h | h) | h) | h
    · exact (C.pathP.le.vertexSet_mono h).2 rfl
    · exact (C.pathQ.le.vertexSet_mono h).2 rfl
    · exact disjoint_left.mp (L.disjoint hs₀.symm) hv h
    · exact disjoint_left.mp (L.disjoint hr₀.symm) hv h
  have hDord {R : Graph V E} (hR : V(R) ⊆ V(D.P) ∪ V(D.Q))
      (i : Fin 6) (hi : i ≠ 0) (hir : i ≠ r) (his : i ≠ s) :
      Disjoint V(R) V(L.path i) :=
    ((((hPo i hi hir his).union_left (hQo i hi hir his)).union_left
      (L.disjoint his.symm)).union_left (L.disjoint hir.symm)).mono_left (hR.trans hDV)
  have switch {P : Graph V E} {a b c d : V} {H : Graph V E}
      (h : IsCoterminalOn H P a b c d) : IsCoterminalOn H P b a c d := by
    rcases h with h | ⟨J,x,y,hJ,hy,hy',hJP,hJV⟩
    · exact Or.inl h
    · exact Or.inr ⟨J,x,y,hJ,hy.symm,hy',hJP,hJV⟩
  have extend_order {T : List V}
      (h : T.Sublist (([L.right s] ++ A ++ [L.right r]) ++ ([L.left r] ++ B ++ [L.left s]))) :
      T.Sublist
        (([L.right s] ++ S.Ω.intervalList (L.bump s).1.2.2.2 (L.bump r).1.2.2.2 ++ [L.right r]) ++
          ([L.left r] ++ S.Ω.intervalList (L.bump r).1.2.2.1 (L.bump s).1.2.2.1 ++ [L.left s])) :=
    h.trans (hW.append hU)
  have finish {P Q : Graph V E} {a b c d : V}
      (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
      (hvPQ : v ∉ V(P) ∪ V(Q))
      (hPord : ∀ i, i ≠ 0 → i ≠ r → i ≠ s → Disjoint V(P) V(L.path i))
      (hQord : ∀ i, i ≠ 0 → i ≠ r → i ≠ s → Disjoint V(Q) V(L.path i))
      (hPr : IsCoterminalOn (L.path r) P (L.left r) (L.right r) a c)
      (hPs : IsCoterminalOn (L.path s) P (L.left s) (L.right s) a c)
      (hQr : IsCoterminalOn (L.path r) Q (L.left r) (L.right r) b d)
      (hQs : IsCoterminalOn (L.path s) Q (L.left s) (L.right s) b d)
      (hDc : S.Ω.IsClockwiseSeq [a,b,c,d])
      (ho : [a,b,c,d].Sublist (([L.right s] ++ A ++ [L.right r]) ++ ([L.left r] ++ B ++ [L.left s]))) :
      False := by
    have cot {P : Graph V E} {a b : V}
        (hPo : ∀ i, i ≠ 0 → i ≠ r → i ≠ s → Disjoint V(P) V(L.path i))
        (hPr : IsCoterminalOn (L.path r) P (L.left r) (L.right r) a b)
        (hPs : IsCoterminalOn (L.path s) P (L.left s) (L.right s) a b)
        (i : Fin 6) (hi : i ≠ 0) : IsCoterminalOn (L.path i) P (L.left i) (L.right i) a b := by
      rcases eq_or_ne i r with rfl | hir
      · exact hPr
      rcases eq_or_ne i s with rfl | his
      · exact hPs
      exact Or.inl (hPo i hi hir his)
    obtain ⟨hP₀,hQ₀⟩ := L.coterminal_middle_cross_disjoint_after_deletion (by decide)
      hv hj hr hrs hP hQ hDc (fun h => hvPQ (Or.inl h)) (fun h => hvPQ (Or.inr h))
      (cot hPord hPr hPs) (cot hQord hQr hQs) (extend_order ho)
    exact hno (L.obstruction_of_middle_cross_avoiding_nonborder_bumps hr hs hP hQ hPQ hP₀ hQ₀
      (fun i hir his => if h : i = 0 then h.symm ▸ hP₀ else hPord i h hir his)
      (fun i hir his => if h : i = 0 then h.symm ▸ hQ₀ else hQord i h hir his)
      (extend_order ho))
  let K := ([L.right s] ++ A ++ [L.right r]) ++ ([L.left r] ++ B)
  have hDorder : [D.a,D.b,D.c,D.d].Sublist (L.left s :: K) := by
    simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using D.ordered
  have hK : K ++ [L.left s] = ([L.right s] ++ A ++ [L.right r]) ++ ([L.left r] ++ B ++ [L.left s]) := by
    simp only [K,List.append_assoc]
  rcases List.sublist_cons_iff.mp hDorder with ho | ⟨T,he,ho⟩
  · exact finish hDP hDQ D.disjoint hDdelete (hDord subset_union_left) (hDord subset_union_right)
      (switch hDPr) hDPs (switch hDQr) hDQs hDc
      (hK ▸ ho.trans (List.prefix_append _ _).sublist)
  · obtain ⟨haa,rfl⟩ := List.cons.inj he
    have ho' : [D.b,D.c,D.d,D.a].Sublist (K ++ [L.left s]) :=
      haa.symm ▸ ho.append (List.Sublist.refl [L.left s])
    exact finish hDQ (rev_bump hDP) D.disjoint.symm (union_comm _ _ ▸ hDdelete)
      (hDord subset_union_right) (hDord subset_union_left) (switch hDQr) hDQs
      (coterminal_swap (switch hDPr)) (coterminal_swap hDPs) (hDc.append_comm (L₁ := [D.a])) (hK ▸ ho')

end Paper2.ExtKNTW18Leaps
