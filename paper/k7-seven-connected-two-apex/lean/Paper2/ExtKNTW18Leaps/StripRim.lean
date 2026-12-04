module

public import Paper2.ExtKNTW18Leaps.RegionLocalization
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section4b

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set List Graph GraphMinor.GM09 GraphMinor.Surface Paper2.ExtKNTW18

variable {V E : Type}

private theorem nested_feet (Ω : CyclicPerm V) {a b c d : V}
    (h : Ω.IsClockwiseSeq [a,b,c,d]) :
    b ∈ Ω.interval a d ∧ c ∈ Ω.interval a d ∧
    a ∈ Ω.interval c b ∧ d ∈ Ω.interval c b := by
  exact ⟨Ω.mem_interval_of_lt h (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp),
    Ω.mem_interval_of_lt h (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp),
    Ω.mem_interval_rotate_right (Ω.mem_interval_of_lt h (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by simp)),
    Ω.mem_interval_rotate_left (Ω.mem_interval_of_lt h (i₁ := 1) (i₂ := 2) (i₃ := 3)
      (by decide) (by decide) (by simp))⟩

/-- The gaps between nested pairs are inside the outer pair and
outside the inner pair. -/
theorem nested_gap_iff (Ω : CyclicPerm V) {a b c d x : V}
    (h : Ω.IsClockwiseSeq [a,b,c,d]) :
    (x ∈ Ω.interval a b ∨ x ∈ Ω.interval c d) ↔
      x ∈ Ω.interval a d ∧ x ∈ Ω.interval c b := by
  obtain ⟨hb,hc,ha',hd'⟩ := nested_feet Ω h
  constructor
  · rintro (h | h)
    · exact ⟨Ω.interval_subset_interval_left hb h, Ω.interval_subset_interval_right ha' h⟩
    · exact ⟨Ω.interval_subset_interval_right hc h, Ω.interval_subset_interval_left hd' h⟩
  · rintro ⟨hin,hout⟩
    have hbc : c ∈ Ω.interval b d :=
      Ω.mem_interval_of_lt h (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
    rw [Ω.interval_eq_union_of_mem hb, Ω.interval_eq_union_of_mem hbc] at hin
    rcases hin with (h | h) | (h | h) | h
    · exact Or.inl h
    · exact (Ω.not_mem_interval_right c b ((show x = b from h) ▸ hout)).elim
    · exact ((disjoint_left.mp (Ω.disjoint_interval_swap b c)) h hout).elim
    · exact (Ω.not_mem_interval_left c b ((show x = c from h) ▸ hout)).elim
    · exact Or.inr h

private theorem bump_boundary_foot {S : Society V E} {P : Graph V E} {a b x : V}
    (hp : IsBump S P a b) (hx : x ∈ V(P)) (hbar : x ∈ S.Ω.bar) : x = a ∨ x = b :=
  hp.2 ⟨hx,hbar⟩

/-- The open outer gap misses every bump of the transaction. -/
theorem outer_gap_avoids_bumps {S : Society V E} {n : ℕ} {P : Fin n → Graph V E}
    {u v : Fin n → V} (hp : ∀ i, IsBump S (P i) (u i) (v i))
    (ho : ∀ i j, i < j → S.Ω.IsClockwiseSeq [u i,u j,v j,v i])
    {f : Fin n} (hf : f.val = 0) {x : V} (hx : x ∈ S.Ω.interval (v f) (u f)) :
    ∀ j, x ∉ V(P j) := by
  intro j hj
  have h := bump_boundary_foot (hp j) hj hx.1.1
  by_cases he : j = f
  · subst j
    exact h.elim (fun e => S.Ω.not_mem_interval_right _ _ (e ▸ hx))
      (fun e => S.Ω.not_mem_interval_left _ _ (e ▸ hx))
  · have hn : f < j := by
      have hjf : j.val ≠ f.val := fun e => he (Fin.ext e)
      change f.val < j.val
      omega
    obtain ⟨hu,hv,_,_⟩ := nested_feet S.Ω (ho f j hn)
    exact disjoint_left.mp (S.Ω.disjoint_interval_swap (v f) (u f)) hx
      (h.elim (fun e => e.symm ▸ hu) (fun e => e.symm ▸ hv))

/-- The open inner gap misses every bump of the transaction. -/
theorem inner_gap_avoids_bumps {S : Society V E} {n : ℕ} {P : Fin n → Graph V E}
    {u v : Fin n → V} (hp : ∀ i, IsBump S (P i) (u i) (v i))
    (ho : ∀ i j, i < j → S.Ω.IsClockwiseSeq [u i,u j,v j,v i])
    {f : Fin n} (hf : f.val + 1 = n) {x : V} (hx : x ∈ S.Ω.interval (u f) (v f)) :
    ∀ j, x ∉ V(P j) := by
  intro j hj
  have h := bump_boundary_foot (hp j) hj hx.1.1
  by_cases he : j = f
  · subst j
    exact h.elim (fun e => S.Ω.not_mem_interval_left _ _ (e ▸ hx))
      (fun e => S.Ω.not_mem_interval_right _ _ (e ▸ hx))
  · have hn : j < f := by
      have hjf : j.val ≠ f.val := fun e => he (Fin.ext e)
      have := j.isLt
      change j.val < f.val
      omega
    obtain ⟨_,_,hu,hv⟩ := nested_feet S.Ω (ho j f hn)
    exact disjoint_left.mp (S.Ω.disjoint_interval_swap (u f) (v f)) hx
      (h.elim (fun e => e.symm ▸ hu) (fun e => e.symm ▸ hv))

/-- The open arcs between adjacent bumps avoid the entire transaction. -/
theorem middle_gap_avoids_bumps {S : Society V E} {n : ℕ} {P : Fin n → Graph V E}
    {u v : Fin n → V} (hp : ∀ i, IsBump S (P i) (u i) (v i))
    (ho : ∀ i j, i < j → S.Ω.IsClockwiseSeq [u i,u j,v j,v i])
    {f g : Fin n} (hfg : f.val + 1 = g.val) {x : V}
    (hx : x ∈ S.Ω.interval (u f) (v f) ∧ x ∈ S.Ω.interval (v g) (u g)) :
    ∀ j, x ∉ V(P j) := by
  intro j hj
  have h := bump_boundary_foot (hp j) hj hx.1.1.1
  rcases lt_trichotomy j f with hfj | rfl | hfj
  · obtain ⟨_,_,hu,hv⟩ := nested_feet S.Ω (ho j f hfj)
    exact disjoint_left.mp (S.Ω.disjoint_interval_swap (u f) (v f)) hx.1
      (h.elim (fun e => e.symm ▸ hu) (fun e => e.symm ▸ hv))
  · exact h.elim (fun e => S.Ω.not_mem_interval_left _ _ (e ▸ hx.1))
      (fun e => S.Ω.not_mem_interval_right _ _ (e ▸ hx.1))
  · have hgj : g ≤ j := by
      have h : f.val < j.val := hfj
      change g.val ≤ j.val
      omega
    rcases hgj.lt_or_eq with hgj | rfl
    · obtain ⟨hu,hv,_,_⟩ := nested_feet S.Ω (ho g j hgj)
      exact disjoint_left.mp (S.Ω.disjoint_interval_swap (v g) (u g)) hx.2
        (h.elim (fun e => e.symm ▸ hu) (fun e => e.symm ▸ hv))
    · exact h.elim (fun e => S.Ω.not_mem_interval_right _ _ (e ▸ hx.2))
        (fun e => S.Ω.not_mem_interval_left _ _ (e ▸ hx.2))

/-- The outer strip contains its bordering bump and the exterior arc. -/
theorem mem_outer_strip {S : Society V E} {n : ℕ} {P : Fin n → Graph V E}
    {u v : Fin n → V} (hp : ∀ i, IsBump S (P i) (u i) (v i)) (f : Fin n) (x : V) :
    x ∈ stripOrbitOuter hp f ↔ x ∈ V(P f) ∨ x ∈ S.Ω.interval (v f) (u f) := by
  simp only [stripOrbitOuter, List.mem_append, S.Ω.mem_intervalList_iff _ _ (hp f).1.2.1.symm,
    vertexSet_eq_support_pathWalkTS (hp f).1.1.symm, mem_ofPred_eq]

/-- The inner strip contains its bordering bump and the interior arc. -/
theorem mem_inner_strip {S : Society V E} {n : ℕ} {P : Fin n → Graph V E}
    {u v : Fin n → V} (hp : ∀ i, IsBump S (P i) (u i) (v i)) (f : Fin n) (x : V) :
    x ∈ stripOrbitInner hp f ↔ x ∈ V(P f) ∨ x ∈ S.Ω.interval (u f) (v f) := by
  simp only [stripOrbitInner, List.mem_append, S.Ω.mem_intervalList_iff _ _ (hp f).1.2.1,
    vertexSet_eq_support_pathWalkTS (hp f).1.1, mem_ofPred_eq]

/-- An interior strip consists of its two bumps and the two gaps
inside the first and outside the second. -/
theorem mem_middle_strip {S : Society V E} {n : ℕ} {P : Fin n → Graph V E}
    {u v : Fin n → V} (hp : ∀ i, IsBump S (P i) (u i) (v i))
    {f g : Fin n} (ho : S.Ω.IsClockwiseSeq [u f,u g,v g,v f]) (x : V) :
    x ∈ stripOrbitBetween hp f g ↔ (x ∈ V(P f) ∨ x ∈ V(P g)) ∨
      (x ∈ S.Ω.interval (u f) (v f) ∧ x ∈ S.Ω.interval (v g) (u g)) := by
  have hl : u f ≠ u g := fun e => (List.nodup_cons.mp ho.1).1 (by simp [e])
  have hr : v g ≠ v f := fun e => by
    have h := ho.1.sublist (List.suffix_append [u f,u g] [v g,v f]).sublist
    exact (List.nodup_cons.mp h).1 (by simp [e])
  have h := nested_gap_iff S.Ω (x := x) ho
  simp only [stripOrbitBetween, List.mem_append,
    S.Ω.mem_intervalList_iff _ _ hl, S.Ω.mem_intervalList_iff _ _ hr,
    vertexSet_eq_support_pathWalkTS (hp g).1.1.symm, vertexSet_eq_support_pathWalkTS (hp f).1.1,
    mem_ofPred_eq]
  tauto

/-- An attachment off the outer side of a bump is on the preceding
bump or in one of the open arcs of that strip. -/
theorem strip_attachment_before {S : Society V E} {n : ℕ} {P : Fin n → Graph V E}
    {u v : Fin n → V} (hp : ∀ i, IsBump S (P i) (u i) (v i))
    (ho : ∀ i j, i < j → S.Ω.IsClockwiseSeq [u i,u j,v j,v i])
    {j : Fin n} {x : V} (hx : x ∈ stripOrbit hp j.castSucc) (hd : x ∉ V(P j)) :
    (j.val = 0 ∧ x ∈ S.Ω.interval (v j) (u j)) ∨
      ∃ l : Fin n, l.val + 1 = j.val ∧
        (x ∈ V(P l) ∨ x ∈ S.Ω.interval (u l) (u j) ∪ S.Ω.interval (v j) (v l)) := by
  have hn : n ≠ 0 := Nat.ne_zero_of_lt j.isLt
  by_cases h : j.castSucc.val = 0
  · rw [stripOrbit,dite_eq_right hn,dite_eq_left h,
      show (⟨0,Nat.pos_of_ne_zero hn⟩ : Fin n) = j from Fin.ext h.symm] at hx
    exact Or.inl ⟨h,((mem_outer_strip hp j x).mp hx).resolve_left hd⟩
  have hj₀ : j.val ≠ 0 := h
  let l : Fin n := ⟨j.val-1,by have := j.isLt; omega⟩
  have hlt : l < j := by change j.val - 1 < j.val; omega
  have hne : j.castSucc.val ≠ n := j.isLt.ne
  rw [stripOrbit,dite_eq_right hn,dite_eq_right h,dite_eq_right hne] at hx
  change x ∈ stripOrbitBetween hp l j at hx
  have hpos : l.val + 1 = j.val := by change j.val-1+1=j.val; omega
  have hh := (mem_middle_strip hp (ho l j hlt) x).mp hx
  exact Or.inr ⟨l,hpos,hh.elim (fun h => Or.inl (h.resolve_right hd))
    (fun h => Or.inr ((nested_gap_iff S.Ω (ho l j hlt)).mpr h))⟩

/-- An attachment off the inner side of a bump is on the following
bump or in one of the open arcs of that strip. -/
theorem strip_attachment_after {S : Society V E} {n : ℕ} {P : Fin n → Graph V E}
    {u v : Fin n → V} (hp : ∀ i, IsBump S (P i) (u i) (v i))
    (ho : ∀ i j, i < j → S.Ω.IsClockwiseSeq [u i,u j,v j,v i])
    {j : Fin n} {x : V} (hx : x ∈ stripOrbit hp j.succ) (hd : x ∉ V(P j)) :
    (j.val + 1 = n ∧ x ∈ S.Ω.interval (u j) (v j)) ∨
      ∃ l : Fin n, l.val = j.val + 1 ∧
        (x ∈ V(P l) ∨ x ∈ S.Ω.interval (u j) (u l) ∪ S.Ω.interval (v l) (v j)) := by
  have hn : n ≠ 0 := Nat.ne_zero_of_lt j.isLt
  have hz : j.succ.val ≠ 0 := Nat.succ_ne_zero _
  by_cases h : j.succ.val = n
  · have hh : j.val + 1 = n := h
    have he : (⟨n-1,by omega⟩ : Fin n) = j := Fin.ext (by change n-1=j.val; omega)
    rw [stripOrbit,dite_eq_right hn,dite_eq_right hz,dite_eq_left h,he] at hx
    exact Or.inl ⟨h,((mem_inner_strip hp j x).mp hx).resolve_left hd⟩
  have hh : j.val + 1 ≠ n := h
  let l : Fin n := ⟨j.val+1,by have := j.isLt; omega⟩
  have hlt : j < l := by change j.val < j.val + 1; omega
  have he : (⟨j.succ.val-1,by have := j.succ.isLt; omega⟩ : Fin n) = j := Fin.ext (Nat.add_sub_cancel _ _)
  rw [stripOrbit,dite_eq_right hn,dite_eq_right hz,dite_eq_right h,he] at hx
  change x ∈ stripOrbitBetween hp j l at hx
  have hh := (mem_middle_strip hp (ho j l hlt) x).mp hx
  exact Or.inr ⟨l,rfl,hh.elim (fun h => Or.inl (h.resolve_left hd))
    (fun h => Or.inr ((nested_gap_iff S.Ω (ho j l hlt)).mpr h))⟩

namespace OrderedLinkage.RegionBounds

/-- The rank interval of each frame vertex gives exactly the vertex
set of the corresponding cyclic strip, including its bounding bumps. -/
theorem rim_eq_stripOrbit {S : Society V E} {A B : Set V} {n : ℕ}
    {R : OrderedLinkage S.G A B n} {P : Fin n → Graph V E} {u v : Fin n → V}
    (K : R.RegionBounds) (hp : ∀ i, IsBump S (P i) (u i) (v i))
    (hn : n ≠ 0) (hframe : R.frame = S.Ω.bar ∪ ⋃ j, V(P j))
    (horder : ∀ i j, i < j → S.Ω.IsClockwiseSeq [u i,u j,v j,v i])
    (hBump : ∀ i x, x ∈ V(P i) → K.lower x = i.castSucc ∧ K.upper x = i.succ)
    (hBoundary : ∀ x ∈ S.Ω.bar, (∀ i, x ∉ V(P i)) → K.lower x = K.upper x ∧
      ∀ i, i.castSucc < K.lower x ↔ x ∈ S.Ω.interval (u i) (v i))
    (i : Fin (n + 1)) :
    K.rim i = {x | x ∈ stripOrbit hp i} := by
  have hFrameBump (j : Fin n) {x : V} (hx : x ∈ V(P j)) : x ∈ R.frame :=
    hframe.symm ▸ (show x ∈ S.Ω.bar ∪ ⋃ j, V(P j) from Or.inr (mem_iUnion.mpr ⟨j,hx⟩))
  have hFrameBar {x : V} (hx : x ∈ S.Ω.bar) : x ∈ R.frame :=
    hframe.symm ▸ (show x ∈ S.Ω.bar ∪ ⋃ j, V(P j) from Or.inl hx)
  have hRankBump (j : Fin n) {x : V} (hx : x ∈ V(P j)) :
      x ∈ K.rim i ↔ j.val ≤ i.val ∧ i.val ≤ j.val + 1 := by
    have h := hBump j x hx
    change x ∈ R.frame ∧ K.lower x ≤ i ∧ i ≤ K.upper x ↔ _
    rw [h.1,h.2]
    exact ⟨fun h => h.2,fun h => ⟨hFrameBump j hx,h⟩⟩
  have hRankBar {x : V} (hx : x ∈ S.Ω.bar) (havoid : ∀ j, x ∉ V(P j)) :
      x ∈ K.rim i ↔ i = K.lower x := by
    have h := (hBoundary x hx havoid).1
    exact ⟨fun hr => le_antisymm (hr.2.2.trans_eq h.symm) hr.2.1,
      fun e => ⟨hFrameBar hx,e.symm.le,e.le.trans_eq h⟩⟩
  have hBnd {x : V} (hx : x ∈ R.frame) (hd : ¬ ∃ j, x ∈ V(P j)) : x ∈ S.Ω.bar :=
    (show x ∈ S.Ω.bar ∪ ⋃ j, V(P j) from hframe ▸ hx).resolve_right (fun h => hd (mem_iUnion.mp h))
  have hAvoid {x : V} (hd : ¬ ∃ j, x ∈ V(P j)) (j : Fin n) : x ∉ V(P j) := fun h => hd ⟨j,h⟩
  by_cases hi₀ : i.val = 0
  · let f : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    rw [stripOrbit,dite_eq_right hn,dite_eq_left hi₀]
    ext x
    change x ∈ K.rim i ↔ x ∈ stripOrbitOuter hp f
    rw [mem_outer_strip hp f x]
    constructor
    · intro hx
      by_cases hb : ∃ j, x ∈ V(P j)
      · obtain ⟨j,hj⟩ := hb
        have h := ((hRankBump j hj).mp hx).1
        have hej : j = f := Fin.ext (by change j.val = 0; omega)
        exact Or.inl (hej ▸ hj)
      · have hxB := hBnd hx.1 hb
        have he := (hRankBar hxB (hAvoid hb)).mp hx
        have hnot : x ∉ S.Ω.interval (u f) (v f) := by
          intro h
          have hh := ((hBoundary x hxB (hAvoid hb)).2 f).mpr h
          rw [← he] at hh
          have hh' : 0 < i.val := hh
          omega
        exact Or.inr ((S.Ω.mem_interval_or_interval_swap (hp f).1.2.2.1 (hp f).1.2.2.2 hxB
          (hp f).1.2.1 (fun e => hb ⟨f,e.symm ▸ (hp f).1.1.left_mem⟩)
          (fun e => hb ⟨f,e.symm ▸ (hp f).1.1.right_mem⟩)).resolve_left hnot)
    · rintro (hx | hx)
      · exact (hRankBump f hx).mpr (by change 0 ≤ i.val ∧ i.val ≤ 0+1; omega)
      · have ha := outer_gap_avoids_bumps hp horder (f := f) rfl hx
        apply (hRankBar hx.1.1 ha).mpr
        have hno : ¬ f.castSucc < K.lower x := fun h =>
          disjoint_left.mp (S.Ω.disjoint_interval_swap (v f) (u f)) hx
            (((hBoundary x hx.1.1 ha).2 f).mp h)
        apply Fin.ext
        have hh : (K.lower x).val ≤ f.val := le_of_not_gt hno
        change i.val = (K.lower x).val
        have hf : f.val = 0 := rfl
        omega
  by_cases hin : i.val = n
  · let f : Fin n := ⟨n - 1, by omega⟩
    have hf : f.val + 1 = n := by change n-1+1=n; omega
    rw [stripOrbit,dite_eq_right hn,dite_eq_right hi₀,dite_eq_left hin]
    ext x
    change x ∈ K.rim i ↔ x ∈ stripOrbitInner hp f
    rw [mem_inner_strip hp f x]
    constructor
    · intro hx
      by_cases hb : ∃ j, x ∈ V(P j)
      · obtain ⟨j,hj⟩ := hb
        have h := ((hRankBump j hj).mp hx).2
        have hjlt := j.isLt
        exact Or.inl ((Fin.ext (show j.val = f.val from by omega) : j = f) ▸ hj)
      · have hxB := hBnd hx.1 hb
        have he := (hRankBar hxB (hAvoid hb)).mp hx
        apply Or.inr (((hBoundary x hxB (hAvoid hb)).2 f).mp ?_)
        rw [← he]
        change f.val < i.val
        omega
    · rintro (hx | hx)
      · exact (hRankBump f hx).mpr (by omega)
      · have ha := inner_gap_avoids_bumps hp horder hf hx
        apply (hRankBar hx.1.1 ha).mpr
        have hh := ((hBoundary x hx.1.1 ha).2 f).mpr hx
        have hlow : f.val < (K.lower x).val := hh
        have hhigh := (K.lower x).isLt
        apply Fin.ext
        omega
  let f : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
  let g : Fin n := ⟨i.val, by have := i.isLt; omega⟩
  have hf : f.val + 1 = i.val := by change i.val - 1 + 1 = i.val; omega
  have hg : g.val = i.val := rfl
  have hfg : f < g := by change f.val < g.val; omega
  rw [stripOrbit,dite_eq_right hn,dite_eq_right hi₀,dite_eq_right hin]
  ext x
  change x ∈ K.rim i ↔ x ∈ stripOrbitBetween hp f g
  rw [mem_middle_strip hp (horder f g hfg) x]
  constructor
  · intro hx
    by_cases hb : ∃ j, x ∈ V(P j)
    · obtain ⟨j,hj⟩ := hb
      obtain ⟨h₁,h₂⟩ := (hRankBump j hj).mp hx
      have hjfg : j = f ∨ j = g := by
        by_cases h : j.val = g.val
        · exact Or.inr (Fin.ext h)
        · exact Or.inl (Fin.ext (by omega))
      exact Or.inl (hjfg.elim (fun e => Or.inl (e ▸ hj)) (fun e => Or.inr (e ▸ hj)))
    · have hxB := hBnd hx.1 hb
      have he := (hRankBar hxB (hAvoid hb)).mp hx
      have hfi : x ∈ S.Ω.interval (u f) (v f) :=
        ((hBoundary x hxB (hAvoid hb)).2 f).mp (he ▸ (show f.val < i.val by omega))
      have hgo : x ∉ S.Ω.interval (u g) (v g) := by
        intro h
        have hh := ((hBoundary x hxB (hAvoid hb)).2 g).mpr h
        have hh' : g.val < (K.lower x).val := hh
        have he' := congrArg Fin.val he
        omega
      exact Or.inr ⟨hfi,((S.Ω.mem_interval_or_interval_swap (hp g).1.2.2.1
        (hp g).1.2.2.2 hxB (hp g).1.2.1
        (fun e => hb ⟨g,e.symm ▸ (hp g).1.1.left_mem⟩)
        (fun e => hb ⟨g,e.symm ▸ (hp g).1.1.right_mem⟩))).resolve_left hgo⟩
  · rintro ((hx | hx) | hx)
    · exact (hRankBump f hx).mpr (by omega)
    · exact (hRankBump g hx).mpr (by omega)
    · have ha := middle_gap_avoids_bumps hp horder (hf.trans hg.symm) hx
      apply (hRankBar hx.1.1.1 ha).mpr
      have hlow : f.val < (K.lower x).val := ((hBoundary x hx.1.1.1 ha).2 f).mpr hx.1
      have hnot : ¬ g.castSucc < K.lower x := fun h =>
        disjoint_left.mp (S.Ω.disjoint_interval_swap (v g) (u g)) hx.2
          (((hBoundary x hx.1.1.1 ha).2 g).mp h)
      have hhigh : (K.lower x).val ≤ g.val := le_of_not_gt hnot
      apply Fin.ext
      omega

end OrderedLinkage.RegionBounds

end Paper2.ExtKNTW18Leaps
