module

public import Paper2.ExtLinkages.TurtleMatching
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.Section3a

/-! Moving the neck ends while retaining the turtle's far-side
attachments. In particular, bodies on the same side of the two
internal neck toes can use just one of the neck bumps. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor.GM09

private theorem closed_interval_split {V : Type} {Ω : CyclicPerm V} {a b c : V}
    (h : b ∈ Ω.interval a c) :
    closedSocietyInterval Ω a c = closedSocietyInterval Ω a b ∪ closedSocietyInterval Ω b c := by
  ext w
  simp only [closedSocietyInterval, Ω.interval_eq_union_of_mem h, mem_union,
    mem_insert_iff, mem_singleton_iff]
  tauto

private theorem closed_interval_left {V : Type} {Ω : CyclicPerm V} {a b c : V}
    (h : b ∈ Ω.interval a c) :
    closedSocietyInterval Ω a b ⊆ closedSocietyInterval Ω a c := by
  rw [closed_interval_split h]
  exact subset_union_left

private theorem closed_interval_right {V : Type} {Ω : CyclicPerm V} {a b c : V}
    (h : b ∈ Ω.interval a c) :
    closedSocietyInterval Ω b c ⊆ closedSocietyInterval Ω a c := by
  rw [closed_interval_split h]
  exact subset_union_right

private theorem closed_interval_in_bar {V : Type} {Ω : CyclicPerm V} {u v : V}
    (hu : u ∈ Ω.bar) (hv : v ∈ Ω.bar) :
    closedSocietyInterval Ω u v ⊆ Ω.bar := by
  rintro z ((rfl | rfl) | hz)
  · exact hu
  · exact hv
  · exact hz.1.1

private theorem turtle_legs_far {V E : Type} {S : Society V E}
    {u v : Fin 3 → V} {P : Fin 2 → Graph V E}
    (hcw : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (hP : ∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc)) (i : Fin 2) :
    V(P i) ∩ S.Ω.bar ⊆ S.Ω.interval (v 2) (u 2) := by
  have hrot : S.Ω.IsClockwiseSeq [v 2, u 0, u 1, v 0, v 1, u 2] :=
    (show S.Ω.IsClockwiseSeq ([u 0, u 1, v 0, v 1, u 2] ++ [v 2]) from hcw).append_comm
  rintro z hz
  rcases (hP i).2 hz with rfl | rfl <;> fin_cases i
  · exact S.Ω.mem_interval_of_lt hrot (i₁ := 0) (i₂ := 1) (i₃ := 5) (by decide) (by decide) (by simp)
  · exact S.Ω.mem_interval_of_lt hrot (i₁ := 0) (i₂ := 2) (i₃ := 5) (by decide) (by decide) (by simp)
  · exact S.Ω.mem_interval_of_lt hrot (i₁ := 0) (i₂ := 3) (i₃ := 5) (by decide) (by decide) (by simp)
  · exact S.Ω.mem_interval_of_lt hrot (i₁ := 0) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp)

/-- The body attachments stay in their original far-side classes as
either neck end is moved to an internal boundary point of the neck
interval. -/
theorem turtle_attachments_after_neck_end_replacement {V E : Type} {S : Society V E}
    {u v : Fin 3 → V} {P : Fin 2 → Graph V E} {b : Fin 2 → V} {x : V}
    (hcw : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (hP : ∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc))
    (hx : x ∈ S.Ω.interval (u 2) (v 2))
    (hb : ∀ i, b i ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2})
    (hbl : ¬ ({b 0, b 1} : Set V) ⊆ V(P 0) ∪ closedSocietyInterval S.Ω (v 2) (u 0))
    (hbr : ¬ ({b 0, b 1} : Set V) ⊆ V(P 1) ∪ closedSocietyInterval S.Ω (v 1) (u 2)) :
    ((∀ i, b i ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω x (u 2)) \ {u 2, x}) ∧
      ¬ ({b 0, b 1} : Set V) ⊆ V(P 0) ∪ closedSocietyInterval S.Ω x (u 0)) ∧
    ((∀ i, b i ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) x) \ {x, v 2}) ∧
      ¬ ({b 0, b 1} : Set V) ⊆ V(P 1) ∪ closedSocietyInterval S.Ω (v 1) x) := by
  have hu : u 2 ∈ S.Ω.bar := (hcw.2.1 _ (by simp))
  have hv : v 2 ∈ S.Ω.bar := (hcw.2.1 _ (by simp))
  have hfar (i : Fin 2) (hi : b i ∈ S.Ω.bar) : b i ∈ S.Ω.interval (v 2) (u 2) := by
    rcases (hb i).1 with (h | h) | ((he | he) | h)
    · exact turtle_legs_far hcw hP 0 ⟨h, hi⟩
    · exact turtle_legs_far hcw hP 1 ⟨h, hi⟩
    · exact ((hb i).2 (Or.inr he)).elim
    · exact ((hb i).2 (Or.inl he)).elim
    · exact h
  have havoid (i : Fin 2) : b i ∉ closedSocietyInterval S.Ω (u 2) (v 2) := by
    intro hi
    have h := hfar i (closed_interval_in_bar hu hv hi)
    rcases hi with (he | he) | hi
    · exact ((hb i).2 (Or.inl he))
    · exact ((hb i).2 (Or.inr he))
    · exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap (v 2) (u 2)) h hi
  have hne (i : Fin 2) : b i ≠ x := fun he => havoid i (Or.inr (he.symm ▸ hx))
  have hcw' : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, x, v 2] :=
    insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1]) (R := []) hcw hx
  have hrot : S.Ω.IsClockwiseSeq [x, v 2, u 0, u 1, v 0, v 1, u 2] :=
    (show S.Ω.IsClockwiseSeq ([u 0, u 1, v 0, v 1, u 2] ++ [x, v 2]) from hcw').append_comm
  have hleft : v 2 ∈ S.Ω.interval x (u 0) :=
    S.Ω.mem_interval_of_lt hrot (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)
  have hright : u 2 ∈ S.Ω.interval (v 1) x :=
    S.Ω.mem_interval_of_lt hcw' (i₁ := 3) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i
    refine ⟨?_, ?_⟩
    · exact union_subset_union_right _ (closed_interval_right (S.Ω.mem_interval_rotate_left hx)) (hb i).1
    · rintro (he | he)
      · exact (hb i).2 (Or.inl he)
      · exact hne i he
  · intro h
    apply hbl
    have keep (i : Fin 2) (hi : b i ∈ ({b 0, b 1} : Set V)) :
        b i ∈ V(P 0) ∪ closedSocietyInterval S.Ω (v 2) (u 0) := by
      have hi' := h hi
      rw [closed_interval_split hleft] at hi'
      rcases hi' with hp | hz | hz
      · exact Or.inl hp
      · exact (havoid i (closed_interval_right hx hz)).elim
      · exact Or.inr hz
    rintro z (rfl | rfl)
    · exact keep 0 (Or.inl rfl)
    · exact keep 1 (Or.inr rfl)
  · intro i
    refine ⟨?_, ?_⟩
    · exact union_subset_union_right _ (closed_interval_left (S.Ω.mem_interval_rotate_right hx)) (hb i).1
    · rintro (he | he)
      · exact hne i he
      · exact (hb i).2 (Or.inr he)
  · intro h
    apply hbr
    have keep (i : Fin 2) (hi : b i ∈ ({b 0, b 1} : Set V)) :
        b i ∈ V(P 1) ∪ closedSocietyInterval S.Ω (v 1) (u 2) := by
      have hi' := h hi
      rw [closed_interval_split hright] at hi'
      rcases hi' with hp | hz | hz
      · exact Or.inl hp
      · exact Or.inr hz
      · exact (havoid i (closed_interval_left hx hz)).elim
    rintro z (rfl | rfl)
    · exact keep 0 (Or.inl rfl)
    · exact keep 1 (Or.inr rfl)

/-- The two body starts of a disjoint-body turtle can both use a
single neck bump whenever they lie on the same side of the split. -/
theorem turtle_split_neck_same_side_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      (∃ (u v : Fin 3 → V) (P Q : Fin 2 → Graph V (Sym2 V)) (K : Graph V (Sym2 V))
        (a b : Fin 2 → V) (x : V),
        S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2] ∧
        (∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc)) ∧
        x ∈ S.Ω.interval (u 2) (v 2) ∧
        ((IsBump S K (u 2) x ∧ ∀ i, a i ∈ S.Ω.interval (u 2) x) ∨
          (IsBump S K x (v 2) ∧ ∀ i, a i ∈ S.Ω.interval x (v 2))) ∧
        Disjoint V(P 0) V(P 1) ∧ (∀ i, Disjoint V(P i) V(K)) ∧
        (∀ j, b j ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2}) ∧
        ¬ ({b 0, b 1} : Set V) ⊆ V(P 0) ∪ closedSocietyInterval S.Ω (v 2) (u 0) ∧
        ¬ ({b 0, b 1} : Set V) ⊆ V(P 1) ∪ closedSocietyInterval S.Ω (v 1) (u 2) ∧
        (∀ i, IsGraphPathWithEnds S.G (Q i) (a i) (b i) ∧
          Disjoint (V(Q i) \ {a i, b i}) (V(P 0) ∪ V(P 1) ∪ V(K) ∪ S.Ω.bar)) ∧
        Disjoint V(Q 0) V(Q 1)) → IsMinor (clique 6) G := by
  obtain ⟨L, hL, hm⟩ := turtle_disjoint_bodies_neck_path_minor_of_deep_nest
  refine ⟨L, hL, ?_⟩
  intro V _ G S S₀ N s hs hSG hcomp hn
    ⟨u, v, P, Q, K, a, b, x, hcw, hP, hx, hK, hPd, hPK, hb, hbl, hbr, hQ, hQd⟩
  obtain ⟨⟨hbl', hl⟩, ⟨hbr', hr⟩⟩ :=
    turtle_attachments_after_neck_end_replacement hcw hP hx hb hbl hbr
  have hcw' : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, x, v 2] :=
    insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1]) (R := []) hcw hx
  rcases hK with ⟨hK, ha⟩ | ⟨hK, ha⟩
  · have horder : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, x] := hcw'.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    refine hm hs hSG hcomp hn ⟨u, ![v 0, v 1, x], P, Q, K, ∅, a, b, horder, ?_,
      Or.inl ⟨hK, rfl⟩, hK.1.1, hPd, hPK, hbl', hl, hbr, ?_, hQd⟩
    · intro i
      fin_cases i
      · exact hP 0
      · exact hP 1
    · exact fun i => ⟨⟨ha i, Set.notMem_empty _⟩, hQ i⟩
  · have horder : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, x, v 2] := hcw'.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    refine hm hs hSG hcomp hn ⟨![u 0, u 1, x], v, P, Q, K, ∅, a, b, horder, ?_,
      Or.inl ⟨hK, rfl⟩, hK.1.1, hPd, hPK, hbr', hbl, hr, ?_, hQd⟩
    · intro i
      fin_cases i
      · exact hP 0
      · exact hP 1
    · exact fun i => ⟨⟨ha i, Set.notMem_empty _⟩, hQ i⟩


private theorem body_far_end {V E : Type} {S : Society V E}
    {u v : Fin 3 → V} {P : Fin 2 → Graph V E} {z : V}
    (hcw : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (hP : ∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc))
    (hz : z ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2})
    (hzb : z ∈ S.Ω.bar) : z ∈ S.Ω.interval (v 2) (u 2) := by
  rcases hz.1 with (h | h) | ((he | he) | h)
  · exact turtle_legs_far hcw hP 0 ⟨h, hzb⟩
  · exact turtle_legs_far hcw hP 1 ⟨h, hzb⟩
  · exact (hz.2 (Or.inr he)).elim
  · exact (hz.2 (Or.inl he)).elim
  · exact h

private theorem body_far_end_bar_of_off_legs {V E : Type} {S : Society V E}
    {u v : Fin 3 → V} {P : Fin 2 → Graph V E} {z : V}
    (hcw : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (hz : z ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2})
    (hoff : ∀ i, z ∉ V(P i)) : z ∈ S.Ω.bar := by
  apply closed_interval_in_bar (u := v 2) (v := u 2) (hcw.2.1 _ (by simp)) (hcw.2.1 _ (by simp))
  rcases hz.1 with (h | h) | h
  · exact (hoff 0 h).elim
  · exact (hoff 1 h).elim
  · exact h

private theorem split_turtle_bodies_form_matching {V E : Type}
    {S : Society V E} {u v : Fin 3 → V} {a b e : Fin 2 → V} {P Q : Fin 2 → Graph V E}
    {K : Graph V E}
    (hcw : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (hP : ∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc))
    (ha : ∀ i, a i ∈ S.Ω.interval (u 2) (v 2))
    (hb : ∀ i, b i ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2})
    (hd : Disjoint V(P 0) V(P 1))
    (hother : ∀ j, b 0 ∈ V(P j) → b 1 ∉ V(P j))
    (hQ : ∀ i, IsGraphPathWithEnds S.G (Q i) (a i) (b i))
    (hQi : ∀ i, Disjoint (V(Q i) \ {a i, b i}) (V(P 0) ∪ V(P 1) ∪ V(K) ∪ S.Ω.bar))
    (hQd : Disjoint V(Q 0) V(Q 1))
    (hPK : ∀ i, Disjoint V(P i) V(K))
    (haK : ∀ i, a i ∉ V(K)) (hbK : ∀ i, b i ∉ V(K))
    (he : ∀ i, (∃ j : Fin 2, b i ∈ V(P j) ∧ e i ∈ ({u j.castSucc, v j.castSucc} : Set V)) ∨
      (e i = b i ∧ ∀ j, b i ∉ V(P j))) :
    ∃ F : Fin 2 → Graph V E, (∀ i, S.IsOmegaPathWithEnds (F i) (e i) (a i)) ∧
      (∀ i, e i ∈ S.Ω.interval (v 2) (u 2)) ∧ Disjoint V(F 0) V(F 1) ∧
      (∀ i, Disjoint V(F i) V(K)) ∧
      (∀ i j, b i ∉ V(P j) → Disjoint V(F i) V(P j)) := by
  let J (i : Fin 2) := {z | ∃ j, b i ∈ V(P j) ∧ z ∈ V(P j)}
  have haP (i j : Fin 2) : a i ∉ V(P j) := fun h =>
    Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) (ha i)
      (turtle_legs_far hcw hP j ⟨h, (ha i).1.1⟩)
  have hcommon (i j : Fin 2) {z : V} (hzQ : z ∈ V(Q i)) (hzP : z ∈ V(P j)) :
      z = b i := by
    by_contra h
    have hp : z ∈ V(P 0) ∪ V(P 1) := by
      fin_cases j
      · exact Or.inl hzP
      · exact Or.inr hzP
    exact Set.disjoint_left.mp (hQi i) ⟨hzQ, by
      rintro (rfl | he')
      · exact haP i j hzP
      · exact h he'⟩ (Or.inl (Or.inl hp))
  have hfar (i : Fin 2) :
      ∃ F, IsGraphPathWithEnds S.G F (e i) (a i) ∧ e i ∈ S.Ω.interval (v 2) (u 2) ∧
        V(F) ⊆ V(Q i) ∪ J i := by
    rcases he i with ⟨j, hbP, heP⟩ | ⟨hee, hoff⟩
    · have heV : e i ∈ V(P j) := by
        rcases heP with h | h
        · exact h.symm ▸ (hP j).1.1.left_mem
        · exact h.symm ▸ (hP j).1.1.right_mem
      have heB : e i ∈ S.Ω.bar := (hP j).1.2.2.elim (fun hu hv => by
        rcases heP with h | h
        · exact h.symm ▸ hu
        · exact h.symm ▸ hv)
      obtain ⟨R, hRP, _, hR⟩ := (hP j).1.1.exists_subpath heV hbP
      have hi : V(R) ∩ V(Q i) = {b i} := subset_antisymm
        (fun _ ⟨hR', hQ'⟩ => hcommon i j hQ' (hRP.vertexSet_mono hR'))
        (singleton_subset_iff.mpr ⟨hR.right_mem, (hQ i).right_mem⟩)
      exact ⟨subgraphUnion S.G R (Q i), hR.subgraphUnion (hQ i).symm hi,
        turtle_legs_far hcw hP j ⟨heV, heB⟩, fun _ h => h.elim
          (fun h => Or.inr ⟨j, hbP, hRP.vertexSet_mono h⟩) Or.inl⟩
    · have hbB := body_far_end_bar_of_off_legs hcw (hb i) hoff
      exact ⟨Q i, hee.symm ▸ (hQ i).symm, hee.symm ▸ body_far_end hcw hP (hb i) hbB,
        subset_union_left⟩
  choose F hF hE hsub using hfar
  have hdP {j k : Fin 2} (hne : j ≠ k) : Disjoint V(P j) V(P k) := by
    fin_cases j <;> fin_cases k <;> first | exact (hne rfl).elim | exact hd | exact hd.symm
  have hsep {i j : Fin 2} (hne : i ≠ j) (k : Fin 2) :
      b i ∈ V(P k) → b j ∉ V(P k) := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact hother k
    · intro h₁ h₀
      exact hother k h₀ h₁
    · exact (hne rfl).elim
  have hFsep {i j : Fin 2} (hne : i ≠ j) : Disjoint V(F i) V(F j) := by
    have hQd' : Disjoint V(Q i) V(Q j) := by
      fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim | exact hQd | exact hQd.symm
    refine Set.disjoint_left.mpr (fun z hi hj => ?_)
    rcases hsub i hi with hi | ⟨k, hik, hiz⟩
    · rcases hsub j hj with hj | ⟨k, hjk, hjz⟩
      · exact Set.disjoint_left.mp hQd' hi hj
      · exact hsep hne.symm k hjk ((hcommon i k hi hjz) ▸ hjz)
    · rcases hsub j hj with hj | ⟨l, hjl, hjz⟩
      · exact hsep hne k hik ((hcommon j k hj hiz) ▸ hiz)
      · by_cases h : k = l
        · exact hsep hne k hik (h.symm ▸ hjl)
        · exact Set.disjoint_left.mp (hdP h) hiz hjz
  refine ⟨F, ?_, hE, hFsep (by decide), ?_, ?_⟩
  · exact fun i => ⟨hF i, fun h => Set.disjoint_left.mp
        (S.Ω.disjoint_interval_swap _ _) (ha i) (h ▸ hE i), (hE i).1.1, (ha i).1.1⟩
  · intro i
    refine Set.disjoint_left.mpr (fun z hz hK => ?_)
    rcases hsub i hz with h | ⟨j, _, hj⟩
    · exact Set.disjoint_left.mp (hQi i) ⟨h, by
        rintro (rfl | rfl)
        · exact haK i hK
        · exact hbK i hK⟩ (Or.inl (Or.inr hK))
    · exact Set.disjoint_left.mp (hPK j) hj hK
  · intro i j h
    refine Set.disjoint_left.mpr (fun z hz hj => ?_)
    rcases hsub i hz with hz | ⟨k, hk, hzk⟩
    · exact h ((hcommon i j hz hj) ▸ hj)
    · by_cases heq : k = j
      · exact h (heq ▸ hk)
      · exact Set.disjoint_left.mp (hdP heq) hzk hj

private theorem split_turtle_outside_slot {V : Type} {Ω : CyclicPerm V}
    {u v x y p : V} (hx : x ∈ Ω.interval u v) (hy : y ∈ Ω.interval x v)
    (hp : p ∈ Ω.interval u v \ closedSocietyInterval Ω x y) :
    p ∈ Ω.interval u x ∨ p ∈ Ω.interval y v := by
  have h := hp.1
  rw [Ω.interval_eq_union_of_mem hx, Ω.interval_eq_union_of_mem hy] at h
  rcases h with (h | rfl) | ((h | rfl) | h)
  · exact Or.inl h
  · exact (hp.2 (Or.inl (Or.inl rfl))).elim
  · exact (hp.2 (Or.inr h)).elim
  · exact (hp.2 (Or.inl (Or.inr rfl))).elim
  · exact Or.inr h

private theorem split_turtle_gridlet_of_bodies :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ}
      {e f u v p q x y : V} {A B K M : Graph V (Sym2 V)},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      (S.Ω.IsClockwiseSeq [e, f, u, p, x, y, q, v] ∨
        S.Ω.IsClockwiseSeq [e, f, u, p, y, x, q, v] ∨
        S.Ω.IsClockwiseSeq [f, e, u, p, y, x, q, v]) →
      S.IsOmegaPathWithEnds A e p → S.IsOmegaPathWithEnds B f q →
      S.IsOmegaPathWithEnds K u x → S.IsOmegaPathWithEnds M y v →
      Disjoint V(A) V(B) → Disjoint V(A) V(K) → Disjoint V(A) V(M) →
      Disjoint V(B) V(K) → Disjoint V(B) V(M) → Disjoint V(K) V(M) →
      IsMinor (clique 6) G := by
  obtain ⟨L, hL, hgrid⟩ := gridlet_minor_of_deep_nest
  refine ⟨L, hL, ?_⟩
  intro V _ G S S₀ N s e f u v p q x y A B K M hs hSG hcomp hn hcw hA hB hK hM
    hdAB hdAK hdAM hdBK hdBM hdKM
  have reverse_path {T : Graph V (Sym2 V)} {a b : V} (h : S.IsOmegaPathWithEnds T a b) :
      S.IsOmegaPathWithEnds T b a := ⟨h.1.symm, h.2.1.symm, h.2.2.2, h.2.2.1⟩
  have grid (a b : Fin 4 → V) (F : Fin 4 → Graph V (Sym2 V))
      (hc : S.Ω.IsClockwiseSeq [a 0, a 1, a 2, b 1, a 3, b 0, b 3, b 2] ∨
        S.Ω.IsClockwiseSeq [a 0, a 1, a 2, a 3, b 1, b 0, b 3, b 2])
      (hF : ∀ i, S.IsOmegaPathWithEnds (F i) (a i) (b i))
      (hd : Pairwise fun i j => Disjoint V(F i) V(F j)) : IsMinor (clique 6) G :=
    hgrid a b F hs hSG hcomp hn (hc.elim Or.inl (fun h => Or.inr (Or.inl h))) hF
      (fun i j hij w hw => (Set.disjoint_left.mp (hd hij) hw.1 hw.2).elim)
  rcases hcw with h | h | h
  · have hrot : S.Ω.IsClockwiseSeq [f, u, p, x, y, q, v, e] :=
      (show S.Ω.IsClockwiseSeq ([e] ++ [f, u, p, x, y, q, v]) from h).append_comm
    refine grid ![f, u, p, y] ![q, x, e, v] ![B, K, A, M] (Or.inl hrot) ?_ ?_
    · intro i
      fin_cases i
      · exact hB
      · exact hK
      · exact reverse_path hA
      · exact hM
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact hdAB | exact hdAB.symm | exact hdAK | exact hdAK.symm |
          exact hdAM | exact hdAM.symm | exact hdBK | exact hdBK.symm |
          exact hdBM | exact hdBM.symm | exact hdKM | exact hdKM.symm
  · have hrot : S.Ω.IsClockwiseSeq [f, u, p, y, x, q, v, e] :=
      (show S.Ω.IsClockwiseSeq ([e] ++ [f, u, p, y, x, q, v]) from h).append_comm
    refine grid ![f, u, p, y] ![q, x, e, v] ![B, K, A, M] (Or.inr hrot) ?_ ?_
    · intro i
      fin_cases i
      · exact hB
      · exact hK
      · exact reverse_path hA
      · exact hM
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact hdAB | exact hdAB.symm | exact hdAK | exact hdAK.symm |
          exact hdAM | exact hdAM.symm | exact hdBK | exact hdBK.symm |
          exact hdBM | exact hdBM.symm | exact hdKM | exact hdKM.symm
  · have hrot : S.Ω.IsClockwiseSeq [x, q, v, f, e, u, p, y] :=
      (show S.Ω.IsClockwiseSeq ([f, e, u, p, y] ++ [x, q, v]) from h).append_comm
    refine grid ![x, q, v, e] ![u, f, y, p] ![K, B, M, A] (Or.inl hrot) ?_ ?_
    · intro i
      fin_cases i
      · exact reverse_path hK
      · exact reverse_path hB
      · exact reverse_path hM
      · exact hA
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact hdAB | exact hdAB.symm | exact hdAK | exact hdAK.symm |
          exact hdAM | exact hdAM.symm | exact hdBK | exact hdBK.symm |
          exact hdBM | exact hdBM.symm | exact hdKM | exact hdKM.symm

private theorem split_turtle_far_order {V : Type} {Ω : CyclicPerm V}
    {u v e f : V} {xs : List V} (hcw : Ω.IsClockwiseSeq (v :: u :: xs))
    (he : e ∈ Ω.interval v u) (hf : f ∈ Ω.interval v u) (hne : e ≠ f) :
    Ω.IsClockwiseSeq (v :: e :: f :: u :: xs) ∨ Ω.IsClockwiseSeq (v :: f :: e :: u :: xs) := by
  have hoc := insert_in_clockwise_gap (L := []) (R := xs) hcw he
  rw [Ω.interval_eq_union_of_mem he] at hf
  rcases hf with (h | h) | h
  · exact Or.inr (insert_in_clockwise_gap (L := []) (R := u :: xs) hoc h)
  · exact (hne h.symm).elim
  · exact Or.inl (insert_in_clockwise_gap (L := [v]) (R := xs) hoc h)

/-- With crossed neck bumps and disjoint bodies, bodies that start on
opposite sides of the two internal neck toes give a gridlet. -/
theorem turtle_crossed_neck_opposite_starts_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      (∃ (u v : Fin 3 → V) (P Q : Fin 2 → Graph V (Sym2 V)) (K M : Graph V (Sym2 V))
        (a b : Fin 2 → V) (x y : V),
        S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, y, x, v 2] ∧
        (∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc)) ∧
        IsBump S K (u 2) x ∧ IsBump S M y (v 2) ∧ Disjoint V(K) V(M) ∧
        a 0 ∈ S.Ω.interval (u 2) y ∧ a 1 ∈ S.Ω.interval x (v 2) ∧
        Disjoint V(P 0) V(P 1) ∧ (∀ i, Disjoint V(P i) (V(K) ∪ V(M))) ∧
        (∀ j, b j ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2}) ∧
        (∀ j, b 0 ∈ V(P j) → b 1 ∉ V(P j)) ∧
        (∀ i, IsGraphPathWithEnds S.G (Q i) (a i) (b i) ∧
          Disjoint (V(Q i) \ {a i, b i}) (V(P 0) ∪ V(P 1) ∪ (V(K) ∪ V(M)) ∪ S.Ω.bar)) ∧
        Disjoint V(Q 0) V(Q 1)) → IsMinor (clique 6) G := by
  classical
  obtain ⟨L, hL, hgrid⟩ := split_turtle_gridlet_of_bodies
  refine ⟨L, hL, ?_⟩
  intro V _ G S S₀ N s hs hSG hcomp hn
    ⟨u, v, P, Q, K, M, a, b, x, y, hcw, hP, hK, hM, hdKM, h₀, h₁, hd, hPK, hb, hother, hQ, hQd⟩
  have hfactor : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, a 0, y, x, v 2] :=
    insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1]) (R := [x, v 2]) hcw h₀
  have hfull : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, a 0, y, x, a 1, v 2] :=
    insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1, u 2, a 0, y]) (R := []) hfactor h₁
  have hbase : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2] := hcw.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  have hnear : ∀ i, a i ∈ S.Ω.interval (u 2) (v 2) := by
    intro i
    fin_cases i
    · exact S.Ω.mem_interval_of_lt hfull (i₁ := 4) (i₂ := 5) (i₃ := 9) (by decide) (by decide) (by simp)
    · exact S.Ω.mem_interval_of_lt hfull (i₁ := 4) (i₂ := 8) (i₃ := 9) (by decide) (by decide) (by simp)
  let T := subgraphUnion S.G K M
  have hbar : V(T) ∩ S.Ω.bar ⊆ {u 2, x, y, v 2} := by
    rintro z ⟨hz, hzbar⟩
    rcases hz with hz | hz
    · rcases hK.2 ⟨hz, hzbar⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hM.2 ⟨hz, hzbar⟩ with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  have haT (i : Fin 2) : a i ∉ V(T) := by
    intro h
    have hnd := hfull.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
      not_or, and_true] at hnd
    have nh : a i ∈ ({u 2, x, y, v 2} : Set V) := hbar ⟨h, (hnear i).1.1⟩
    fin_cases i
    · rcases nh with he | he | he | he
      · exact (hnear 0).1.2 (Or.inl he)
      · exact hnd.2.2.2.2.2.1.2.1 he
      · exact hnd.2.2.2.2.2.1.1 he
      · exact (hnear 0).1.2 (Or.inr he)
    · rcases nh with he | he | he | he
      · exact (hnear 1).1.2 (Or.inl he)
      · exact hnd.2.2.2.2.2.2.2.1.1 he.symm
      · exact hnd.2.2.2.2.2.2.1.2.1 he.symm
      · exact (hnear 1).1.2 (Or.inr he)
  have hbT (i : Fin 2) : b i ∉ V(T) := by
    intro h
    have hf : b i ∈ S.Ω.interval (v 2) (u 2) := by
      apply body_far_end hbase hP (hb i)
      apply body_far_end_bar_of_off_legs hbase (hb i)
      exact fun j hp => Set.disjoint_left.mp (hPK j) hp h
    rcases hbar ⟨h, hf.1.1⟩ with he | he | he | he
    · exact hf.1.2 (Or.inr he)
    · have hx : x ∈ S.Ω.interval (u 2) (v 2) :=
        S.Ω.mem_interval_of_lt hcw (i₁ := 4) (i₂ := 6) (i₃ := 7) (by decide) (by decide) (by simp)
      exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hf (he.symm ▸ hx)
    · have hy : y ∈ S.Ω.interval (u 2) (v 2) :=
        S.Ω.mem_interval_of_lt hcw (i₁ := 4) (i₂ := 5) (i₃ := 7) (by decide) (by decide) (by simp)
      exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hf (he.symm ▸ hy)
    · exact hf.1.2 (Or.inl he)
  have hchoose (i : Fin 2) : ∃ e, (∃ j : Fin 2, b i ∈ V(P j) ∧
        e ∈ ({u j.castSucc, v j.castSucc} : Set V)) ∨ (e = b i ∧ ∀ j, b i ∉ V(P j)) := by
    by_cases h : ∃ j, b i ∈ V(P j)
    · obtain ⟨j, hj⟩ := h
      exact ⟨u j.castSucc, Or.inl ⟨j, hj, Or.inl rfl⟩⟩
    · exact ⟨b i, Or.inr ⟨rfl, fun j hj => h ⟨j, hj⟩⟩⟩
  choose e he using hchoose
  obtain ⟨F, hF, hefar, hdF, hFT, _⟩ :=
    split_turtle_bodies_form_matching hbase hP hnear hb hd hother
      (fun i => (hQ i).1) (fun i => (hQ i).2) hQd hPK haT hbT he
  have hdist : e 0 ≠ e 1 := fun h =>
    Set.disjoint_left.mp hdF (hF 0).1.left_mem (h ▸ (hF 1).1.left_mem)
  have hfarc : S.Ω.IsClockwiseSeq [v 2, u 2, a 0, y, x, a 1] := by
    have hcut : S.Ω.IsClockwiseSeq [u 2, a 0, y, x, a 1, v 2] := hfull.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    exact (show S.Ω.IsClockwiseSeq ([u 2, a 0, y, x, a 1] ++ [v 2]) from hcut).append_comm
  have hslots : S.Ω.IsClockwiseSeq [e 0, e 1, u 2, a 0, y, x, a 1, v 2] ∨
      S.Ω.IsClockwiseSeq [e 1, e 0, u 2, a 0, y, x, a 1, v 2] := by
    rcases split_turtle_far_order hfarc (hefar 0) (hefar 1) hdist with h | h
    · exact Or.inl ((show S.Ω.IsClockwiseSeq ([v 2] ++ [e 0, e 1, u 2, a 0, y, x, a 1]) from h).append_comm)
    · exact Or.inr ((show S.Ω.IsClockwiseSeq ([v 2] ++ [e 1, e 0, u 2, a 0, y, x, a 1]) from h).append_comm)
  exact hgrid hs hSG hcomp hn (Or.inr hslots) (hF 0) (hF 1) hK.1 hM.1 hdF
    ((hFT 0).mono_right (fun _ h => Or.inl h)) ((hFT 0).mono_right (fun _ h => Or.inr h))
    ((hFT 1).mono_right (fun _ h => Or.inl h)) ((hFT 1).mono_right (fun _ h => Or.inr h)) hdKM

/-- For crossed split-neck toes, the two disjoint bodies can either
use a single neck bump or furnish an ordinary gridlet with the two
neck bumps. -/
theorem turtle_crossed_neck_disjoint_bodies_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      (∃ (u v : Fin 3 → V) (P Q : Fin 2 → Graph V (Sym2 V)) (K M : Graph V (Sym2 V))
        (a b : Fin 2 → V) (x y : V),
        S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, y, x, v 2] ∧
        (∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc)) ∧
        IsBump S K (u 2) x ∧ IsBump S M y (v 2) ∧ Disjoint V(K) V(M) ∧
        (∀ i, a i ∈ S.Ω.interval (u 2) (v 2) \ closedSocietyInterval S.Ω y x) ∧
        Disjoint V(P 0) V(P 1) ∧ (∀ i, Disjoint V(P i) (V(K) ∪ V(M))) ∧
        (∀ j, b j ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2}) ∧
        ¬ ({b 0, b 1} : Set V) ⊆ V(P 0) ∪ closedSocietyInterval S.Ω (v 2) (u 0) ∧
        ¬ ({b 0, b 1} : Set V) ⊆ V(P 1) ∪ closedSocietyInterval S.Ω (v 1) (u 2) ∧
        (∀ i, IsGraphPathWithEnds S.G (Q i) (a i) (b i) ∧
          Disjoint (V(Q i) \ {a i, b i}) (V(P 0) ∪ V(P 1) ∪ (V(K) ∪ V(M)) ∪ S.Ω.bar)) ∧
        Disjoint V(Q 0) V(Q 1)) → IsMinor (clique 6) G := by
  obtain ⟨L₁, hL₁, hm₁⟩ := turtle_split_neck_same_side_minor_of_deep_nest
  obtain ⟨L₂, _, hm₂⟩ := turtle_crossed_neck_opposite_starts_minor_of_deep_nest
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro V _ G S S₀ N s hs hSG hcomp hn
    ⟨u, v, P, Q, K, M, a, b, x, y, hc, hP, hK, hM, hdKM, ha, hd, hPK, hb, hbl, hbr, hQ, hQd⟩
  have horig : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2] := hc.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  have hy : y ∈ S.Ω.interval (u 2) (v 2) :=
    S.Ω.mem_interval_of_lt hc (i₁ := 4) (i₂ := 5) (i₃ := 7) (by decide) (by decide) (by simp)
  have hx : x ∈ S.Ω.interval y (v 2) :=
    S.Ω.mem_interval_of_lt hc (i₁ := 5) (i₂ := 6) (i₃ := 7) (by decide) (by decide) (by simp)
  have hy' : y ∈ S.Ω.interval (u 2) x :=
    S.Ω.mem_interval_of_lt hc (i₁ := 4) (i₂ := 5) (i₃ := 6) (by decide) (by decide) (by simp)
  have hno_same (j : Fin 2) (h₀ : b 0 ∈ V(P j)) (h₁ : b 1 ∈ V(P j)) : False := by
    fin_cases j
    · apply hbl
      rintro z (rfl | rfl)
      · exact Or.inl h₀
      · exact Or.inl h₁
    · apply hbr
      rintro z (rfl | rfl)
      · exact Or.inl h₀
      · exact Or.inl h₁
  have one {R : Graph V (Sym2 V)} {z : V} (hz : z ∈ S.Ω.interval (u 2) (v 2))
      (hR : V(R) ⊆ V(K) ∪ V(M))
      (hN : (IsBump S R (u 2) z ∧ ∀ i, a i ∈ S.Ω.interval (u 2) z) ∨
        (IsBump S R z (v 2) ∧ ∀ i, a i ∈ S.Ω.interval z (v 2))) :
      IsMinor (clique 6) G := by
    refine hm₁ ((le_max_left _ _).trans hs) hSG hcomp hn
      ⟨u, v, P, Q, R, a, b, z, horig, hP, hz, hN, hd, fun i => (hPK i).mono_right hR,
        hb, hbl, hbr, fun i => ⟨(hQ i).1, ?_⟩, hQd⟩
    exact (hQ i).2.mono_right (union_subset_union_left _ (union_subset_union_right _ hR))
  rcases split_turtle_outside_slot hy hx (ha 0) with h₀ | h₀ <;>
    rcases split_turtle_outside_slot hy hx (ha 1) with h₁ | h₁
  · refine one (S.Ω.interval_subset_interval_right hy hx) subset_union_left
      (Or.inl ⟨hK, ?_⟩)
    intro i
    fin_cases i
    · exact S.Ω.interval_subset_interval_left hy' h₀
    · exact S.Ω.interval_subset_interval_left hy' h₁
  · exact hm₂ ((le_max_right _ _).trans hs) hSG hcomp hn
      ⟨u, v, P, Q, K, M, a, b, x, y, hc, hP, hK, hM, hdKM, h₀, h₁, hd, hPK, hb,
        fun j h h' => hno_same j h h', hQ, hQd⟩
  · let ix : Fin 2 → Fin 2 := ![1, 0]
    exact hm₂ ((le_max_right _ _).trans hs) hSG hcomp hn
      ⟨u, v, P, Q ∘ ix, K, M, a ∘ ix, b ∘ ix, x, y, hc, hP, hK, hM, hdKM, h₁, h₀, hd, hPK,
        fun i => hb (ix i), fun j h h' => hno_same j h' h, fun i => hQ (ix i), hQd.symm⟩
  · refine one hy subset_union_right (Or.inr ⟨hM, ?_⟩)
    intro i
    fin_cases i
    · exact S.Ω.interval_subset_interval_right hx h₀
    · exact S.Ω.interval_subset_interval_right hx h₁


/-- An off-leg endpoint on the far interval is in one of the five open
gaps determined by the leg toes. -/
theorem turtle_off_leg_far_slot {V : Type} {Ω : CyclicPerm V}
    {u v : Fin 3 → V} {t : V}
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (ht : t ∈ Ω.interval (v 2) (u 2))
    (hne : ∀ j : Fin 2, t ≠ u j.castSucc ∧ t ≠ v j.castSucc) :
    t ∈ Ω.interval (v 2) (u 0) ∨ t ∈ Ω.interval (u 0) (u 1) ∨
      t ∈ Ω.interval (u 1) (v 0) ∨ t ∈ Ω.interval (v 0) (v 1) ∨ t ∈ Ω.interval (v 1) (u 2) := by
  have hrot : Ω.IsClockwiseSeq [v 2, u 0, u 1, v 0, v 1, u 2] :=
    (show Ω.IsClockwiseSeq ([u 0, u 1, v 0, v 1, u 2] ++ [v 2]) from hcw).append_comm
  have h₀ : u 0 ∈ Ω.interval (v 2) (u 2) :=
    Ω.mem_interval_of_lt hrot (i₁ := 0) (i₂ := 1) (i₃ := 5) (by decide) (by decide) (by simp)
  have h₁ : u 1 ∈ Ω.interval (u 0) (u 2) :=
    Ω.mem_interval_of_lt hcw (i₁ := 0) (i₂ := 1) (i₃ := 4) (by decide) (by decide) (by simp)
  have h₂ : v 0 ∈ Ω.interval (u 1) (u 2) :=
    Ω.mem_interval_of_lt hcw (i₁ := 1) (i₂ := 2) (i₃ := 4) (by decide) (by decide) (by simp)
  have h₃ : v 1 ∈ Ω.interval (v 0) (u 2) :=
    Ω.mem_interval_of_lt hcw (i₁ := 2) (i₂ := 3) (i₃ := 4) (by decide) (by decide) (by simp)
  rw [Ω.interval_eq_union_of_mem h₀, Ω.interval_eq_union_of_mem h₁,
    Ω.interval_eq_union_of_mem h₂, Ω.interval_eq_union_of_mem h₃] at ht
  rcases ht with (h | h) | ((h | h) | ((h | h) | ((h | h) | h)))
  · exact Or.inl h
  · exact ((hne 0).1 h).elim
  · exact Or.inr (Or.inl h)
  · exact ((hne 1).1 h).elim
  · exact Or.inr (Or.inr (Or.inl h))
  · exact ((hne 0).2 h).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact ((hne 1).2 h).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

private theorem turtle_split_central_attachment_minor :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ}
      {u₀ u₁ v₀ v₁ k p l t : V} {P₀ P₁ A K : Graph V (Sym2 V)},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      S.Ω.IsClockwiseSeq [u₀, u₁, v₀, v₁, k, p, l] →
      (t ∈ S.Ω.interval u₀ u₁ ∨ t ∈ S.Ω.interval u₁ v₀ ∨ t ∈ S.Ω.interval v₀ v₁) →
      S.IsOmegaPathWithEnds P₀ u₀ v₀ → S.IsOmegaPathWithEnds P₁ u₁ v₁ →
      S.IsOmegaPathWithEnds A t p → S.IsOmegaPathWithEnds K k l →
      Disjoint V(P₀) V(P₁) → Disjoint V(P₀) V(A) → Disjoint V(P₀) V(K) →
      Disjoint V(P₁) V(A) → Disjoint V(P₁) V(K) → Disjoint V(A) V(K) →
      IsMinor (clique 6) G := by
  obtain ⟨L₁, hL₁, hthree⟩ := three_crossed_paths_minor_of_deep_nest
  obtain ⟨L₂, _, hgrid⟩ := gridlet_minor_of_deep_nest
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro V _ G S S₀ N s u₀ u₁ v₀ v₁ k p l t P₀ P₁ A K hs hSG hcomp hn
    hc ht hP₀ hP₁ hA hK hdPP hdP₀A hdP₀K hdP₁A hdP₁K hdAK
  have reverse_path {R : Graph V (Sym2 V)} {a b : V} (h : S.IsOmegaPathWithEnds R a b) :
      S.IsOmegaPathWithEnds R b a := ⟨h.1.symm, h.2.1.symm, h.2.2.2, h.2.2.1⟩
  have grid (a b : Fin 4 → V) (F : Fin 4 → Graph V (Sym2 V))
      (horder : S.Ω.IsClockwiseSeq [a 0, a 1, a 2, b 1, a 3, b 0, b 3, b 2])
      (hF : ∀ i, S.IsOmegaPathWithEnds (F i) (a i) (b i))
      (hd : Pairwise fun i j => Disjoint V(F i) V(F j)) : IsMinor (clique 6) G :=
    hgrid a b F ((le_max_right _ _).trans hs) hSG hcomp hn (Or.inl horder) hF
      (fun i j hij w hw => (Set.disjoint_left.mp (hd hij) hw.1 hw.2).elim)
  rcases ht with ht | ht | ht
  · have hall : S.Ω.IsClockwiseSeq [u₀, t, u₁, v₀, v₁, k, p, l] :=
      insert_in_clockwise_gap (L := []) (R := [v₀, v₁, k, p, l]) hc ht
    have hrot : S.Ω.IsClockwiseSeq [t, u₁, v₀, v₁, k, p, l, u₀] :=
      (show S.Ω.IsClockwiseSeq ([u₀] ++ [t, u₁, v₀, v₁, k, p, l]) from hall).append_comm
    refine grid ![t, u₁, v₀, k] ![p, v₁, u₀, l] ![A, P₁, P₀, K] hrot ?_ ?_
    · intro i
      fin_cases i
      · exact hA
      · exact hP₁
      · exact reverse_path hP₀
      · exact hK
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact hdPP | exact hdPP.symm |
          exact hdP₀A | exact hdP₀A.symm | exact hdP₀K | exact hdP₀K.symm |
          exact hdP₁A | exact hdP₁A.symm | exact hdP₁K | exact hdP₁K.symm |
          exact hdAK | exact hdAK.symm
  · have hall : S.Ω.IsClockwiseSeq [u₀, u₁, t, v₀, v₁, k, p, l] :=
      insert_in_clockwise_gap (L := [u₀]) (R := [v₁, k, p, l]) hc ht
    let a : Fin 3 → V := ![u₀, u₁, t]
    let b : Fin 3 → V := ![v₀, v₁, p]
    let F : Fin 3 → Graph V (Sym2 V) := ![P₀, P₁, A]
    have horder : S.Ω.IsClockwiseSeq [a 0, a 1, a 2, b 0, b 1, b 2] := hall.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    have hF : ∀ i, S.IsOmegaPathWithEnds (F i) (a i) (b i) := by
      intro i
      fin_cases i
      · exact hP₀
      · exact hP₁
      · exact hA
    refine hthree a b ((le_max_left _ _).trans hs) hSG hcomp hn
      (fun i => hcomp.2.1.symm ▸ (hF i).2.2.1) (fun i => hcomp.2.1.symm ▸ (hF i).2.2.2)
      (fun i => (hF i).2.1) (hcomp.2.1.symm ▸ three_crossings_of_clockwise horder)
      ⟨F, fun i => (hF i).1, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact hdPP | exact hdPP.symm |
        exact hdP₀A | exact hdP₀A.symm | exact hdP₁A | exact hdP₁A.symm
  · have hall : S.Ω.IsClockwiseSeq [u₀, u₁, v₀, t, v₁, k, p, l] :=
      insert_in_clockwise_gap (L := [u₀, u₁]) (R := [k, p, l]) hc ht
    have hrot : S.Ω.IsClockwiseSeq [v₁, k, p, l, u₀, u₁, v₀, t] :=
      (show S.Ω.IsClockwiseSeq ([u₀, u₁, v₀, t] ++ [v₁, k, p, l]) from hall).append_comm
    refine grid ![v₁, k, p, u₀] ![u₁, l, t, v₀] ![P₁, K, A, P₀] hrot ?_ ?_
    · intro i
      fin_cases i
      · exact reverse_path hP₁
      · exact hK
      · exact reverse_path hA
      · exact hP₀
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact hdPP | exact hdPP.symm |
          exact hdP₀A | exact hdP₀A.symm | exact hdP₀K | exact hdP₀K.symm |
          exact hdP₁A | exact hdP₁A.symm | exact hdP₁K | exact hdP₁K.symm |
          exact hdAK | exact hdAK.symm

private noncomputable def splitReversedOneLegLabels : Fin 5 ⊕ Fin 5 ≃ Fin 10 :=
  Equiv.ofBijective (Sum.elim ![0, 1, 2, 4, 7] ![8, 3, 5, 6, 9]) (by
    unfold Function.Bijective Function.Injective Function.Surjective
    decide)

private theorem split_turtle_one_leg_reversed_attachments_minor :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ}
      {t : Fin 10 → V} {Ω : CyclicPerm V} {F : Fin 5 → Graph V (Sym2 V)},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      (Ω = S.Ω ∨ Ω = S.Ω.reverse) → Ω.IsClockwiseSeq (List.ofFn t) →
      (∀ i, S.IsOmegaPathWithEnds (F i) (t (![0, 1, 2, 4, 7] i)) (t (![8, 3, 5, 6, 9] i))) →
      Pairwise (fun i j => Disjoint V(F i) V(F j)) → IsMinor (clique 6) G := by
  obtain ⟨s₀, hcomb⟩ := perpendicular_crossed_matching_of_deep_nest 5
  refine ⟨max 1 s₀, le_max_left _ _, ?_⟩
  intro V _ G S S₀ N s t Ω F hs hSG hcomp hn hΩ hcw hF hd
  let a : Fin 5 → V := t ∘ splitReversedOneLegLabels ∘ Sum.inl
  let b : Fin 5 → V := t ∘ splitReversedOneLegLabels ∘ Sum.inr
  have horder : Ω.IsClockwiseSeq [t 0, t 1, t 2, t 3, t 4, t 5, t 6, t 7, t 8, t 9] := hcw
  have convert_cross {x₀ x₁ y₀ y₁ : V} (h : Ω.Crosses x₀ x₁ y₀ y₁) :
      N.Ω.Crosses x₀ x₁ y₀ y₁ := by
    rw [hcomp.2.1]
    rcases hΩ with rfl | rfl
    · exact h
    · exact crosses_reverse_iff.mp h
  have hc₀ : N.Ω.Crosses (a 0) (b 0) (a 4) (b 4) := convert_cross (Or.inl (horder.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)))
  have hc₁ : N.Ω.Crosses (a 1) (b 1) (a 2) (b 2) := convert_cross (Or.inl (horder.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)))
  have hc₂ : N.Ω.Crosses (a 2) (b 2) (a 3) (b 3) := convert_cross (Or.inl (horder.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)))
  have hpartner : ∀ i, ∃ j ≠ i, N.Ω.Crosses (a j) (b j) (a i) (b i) := by
    intro i
    fin_cases i
    · exact ⟨4, by decide, hc₀.symm⟩
    · exact ⟨2, by decide, hc₁.symm⟩
    · exact ⟨1, by decide, hc₁⟩
    · exact ⟨2, by decide, hc₂⟩
    · exact ⟨0, by decide, hc₀⟩
  have h := hcomb a b ((le_max_right _ _).trans hs) hSG hcomp hn
    (fun i => hcomp.2.1.symm ▸ (hF i).2.2.1) (fun i => hcomp.2.1.symm ▸ (hF i).2.2.2)
    (fun i => (hF i).2.1) hpartner ⟨F, fun i => (hF i).1, hd⟩
  exact minor_of_oriented_ten_rail_matching_cap hSG hcomp.1.1.2.1 t splitReversedOneLegLabels Ω
    (by simpa only [hcomp.2.1] using hΩ) hcw h split_neck_turtle_one_leg_reversed_ends_certificate

private noncomputable def consecutiveCrossLabels : Fin 6 ⊕ Fin 6 ≃ Fin 12 :=
  Equiv.ofBijective (Sum.elim ![0, 1, 4, 5, 8, 9] ![2, 3, 6, 7, 10, 11]) (by
    unfold Function.Bijective Function.Injective Function.Surjective
    decide)

private theorem three_consecutive_crosses_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ}
      {t : Fin 12 → V} {F : Fin 6 → Graph V (Sym2 V)},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      S.Ω.IsClockwiseSeq (List.ofFn t) →
      (∀ i, S.IsOmegaPathWithEnds (F i) (t (![0, 1, 4, 5, 8, 9] i)) (t (![2, 3, 6, 7, 10, 11] i))) →
      Pairwise (fun i j => Disjoint V(F i) V(F j)) → IsMinor (clique 6) G := by
  obtain ⟨s₀, hcomb⟩ := perpendicular_crossed_matching_of_deep_nest 6
  refine ⟨max 1 s₀, le_max_left _ _, ?_⟩
  intro V _ G S S₀ N s t F hs hSG hcomp hn hcw hF hd
  let a : Fin 6 → V := t ∘ consecutiveCrossLabels ∘ Sum.inl
  let b : Fin 6 → V := t ∘ consecutiveCrossLabels ∘ Sum.inr
  have horder : N.Ω.IsClockwiseSeq
      [t 0, t 1, t 2, t 3, t 4, t 5, t 6, t 7, t 8, t 9, t 10, t 11] := hcomp.2.1.symm ▸ hcw
  have hc₀ : N.Ω.Crosses (a 0) (b 0) (a 1) (b 1) := Or.inl (horder.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  have hc₁ : N.Ω.Crosses (a 2) (b 2) (a 3) (b 3) := Or.inl (horder.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  have hc₂ : N.Ω.Crosses (a 4) (b 4) (a 5) (b 5) := Or.inl (horder.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  have hpartner : ∀ i, ∃ j ≠ i, N.Ω.Crosses (a j) (b j) (a i) (b i) := by
    intro i
    fin_cases i
    · exact ⟨1, by decide, hc₀.symm⟩
    · exact ⟨0, by decide, hc₀⟩
    · exact ⟨3, by decide, hc₁.symm⟩
    · exact ⟨2, by decide, hc₁⟩
    · exact ⟨5, by decide, hc₂.symm⟩
    · exact ⟨4, by decide, hc₂⟩
  have h := hcomb a b ((le_max_right _ _).trans hs) hSG hcomp hn
    (fun i => hcomp.2.1.symm ▸ (hF i).2.2.1) (fun i => hcomp.2.1.symm ▸ (hF i).2.2.2)
    (fun i => (hF i).2.1) hpartner ⟨F, fun i => (hF i).1, hd⟩
  exact minor_of_clockwise_twelve_rail_matching_cap hSG hcomp.1.1.2.1 t consecutiveCrossLabels
    (hcomp.2.1.symm ▸ hcw) h three_consecutive_crosses_cylinder_certificate

/-- Two disjoint bodies on opposite sides of the gap between the toes
of a noncrossed split neck give a matching cap. If a body reaches a
leg we extend it along a subpath of that leg; when the resulting far
ends occur in reverse order we retain the unused legs. -/
theorem turtle_uncrossed_neck_opposite_starts_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      (∃ (u v : Fin 3 → V) (P Q : Fin 2 → Graph V (Sym2 V)) (K M : Graph V (Sym2 V))
        (a b : Fin 2 → V) (x y : V),
        S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, x, y, v 2] ∧
        (∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc)) ∧
        IsBump S K (u 2) x ∧ IsBump S M y (v 2) ∧ Disjoint V(K) V(M) ∧
        a 0 ∈ S.Ω.interval (u 2) x ∧ a 1 ∈ S.Ω.interval y (v 2) ∧
        Disjoint V(P 0) V(P 1) ∧ (∀ i, Disjoint V(P i) (V(K) ∪ V(M))) ∧
        (∀ j, b j ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2}) ∧
        ¬ ({b 0, b 1} : Set V) ⊆ V(P 0) ∪ closedSocietyInterval S.Ω (v 2) (u 0) ∧
        ¬ ({b 0, b 1} : Set V) ⊆ V(P 1) ∪ closedSocietyInterval S.Ω (v 1) (u 2) ∧
        (∀ i, IsGraphPathWithEnds S.G (Q i) (a i) (b i) ∧
          Disjoint (V(Q i) \ {a i, b i}) (V(P 0) ∪ V(P 1) ∪ (V(K) ∪ V(M)) ∪ S.Ω.bar)) ∧
        Disjoint V(Q 0) V(Q 1)) → IsMinor (clique 6) G := by
  classical
  obtain ⟨L₀, hL₀, hcentral⟩ := turtle_split_central_attachment_minor
  obtain ⟨L₁, _, hgrid⟩ := split_turtle_gridlet_of_bodies
  obtain ⟨L₂, _, hone⟩ := split_turtle_one_leg_reversed_attachments_minor
  obtain ⟨L₃, _, hboth⟩ := three_consecutive_crosses_minor_of_deep_nest
  refine ⟨max (max L₀ L₁) (max L₂ L₃), hL₀.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro V _ G S S₀ N s hs hSG hcomp hn
    ⟨u, v, P, Q, K, M, a, b, x, y, hc, hP, hK, hM, hdKM, h₀, h₁, hd, hPK, hb, hbl, hbr, hQ, hQd⟩
  have hs₀ : L₀ ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
  have hs₁ : L₁ ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
  have hs₂ : L₂ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hs₃ : L₃ ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have reverse_path {H : Graph V (Sym2 V)} {p q : V} (h : S.IsOmegaPathWithEnds H p q) :
      S.IsOmegaPathWithEnds H q p := ⟨h.1.symm, h.2.1.symm, h.2.2.2, h.2.2.1⟩
  have hx : x ∈ S.Ω.interval (u 2) (v 2) :=
    S.Ω.mem_interval_of_lt hc (i₁ := 4) (i₂ := 5) (i₃ := 7) (by decide) (by decide) (by simp)
  have hy : y ∈ S.Ω.interval (u 2) (v 2) :=
    S.Ω.mem_interval_of_lt hc (i₁ := 4) (i₂ := 6) (i₃ := 7) (by decide) (by decide) (by simp)
  have hnear : ∀ i, a i ∈ S.Ω.interval (u 2) (v 2) := by
    intro i
    fin_cases i
    · exact S.Ω.interval_subset_interval_left hx h₀
    · exact S.Ω.interval_subset_interval_right hy h₁
  have horig : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2] := hc.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  have hfactor : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, a 0, x, y, v 2] :=
    insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1]) (R := [y, v 2]) hc h₀
  have hfull : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, a 0, x, y, a 1, v 2] :=
    insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1, u 2, a 0, x]) (R := []) hfactor h₁
  let T := subgraphUnion S.G K M
  have hbar : V(T) ∩ S.Ω.bar ⊆ {u 2, x, y, v 2} := by
    rintro z ⟨hz, hzbar⟩
    rcases hz with hz | hz
    · rcases hK.2 ⟨hz, hzbar⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hM.2 ⟨hz, hzbar⟩ with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  have haT (i : Fin 2) : a i ∉ V(T) := by
    intro h
    have hnd := hfull.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
      not_or, and_true] at hnd
    have nh : a i ∈ ({u 2, x, y, v 2} : Set V) := hbar ⟨h, (hnear i).1.1⟩
    fin_cases i
    · rcases nh with he | he | he | he
      · exact (hnear 0).1.2 (Or.inl he)
      · exact hnd.2.2.2.2.2.1.1 he
      · exact hnd.2.2.2.2.2.1.2.1 he
      · exact (hnear 0).1.2 (Or.inr he)
    · rcases nh with he | he | he | he
      · exact (hnear 1).1.2 (Or.inl he)
      · exact hnd.2.2.2.2.2.2.1.2.1 he.symm
      · exact hnd.2.2.2.2.2.2.2.1.1 he.symm
      · exact (hnear 1).1.2 (Or.inr he)
  have hbT (i : Fin 2) : b i ∉ V(T) := by
    intro h
    have hf : b i ∈ S.Ω.interval (v 2) (u 2) := by
      apply body_far_end horig hP (hb i)
      apply body_far_end_bar_of_off_legs horig (hb i)
      exact fun j hp => Set.disjoint_left.mp (hPK j) hp h
    rcases hbar ⟨h, hf.1.1⟩ with he | he | he | he
    · exact hf.1.2 (Or.inr he)
    · exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hf (he.symm ▸ hx)
    · exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hf (he.symm ▸ hy)
    · exact hf.1.2 (Or.inl he)
  have hno_same (j : Fin 2) (h₀ : b 0 ∈ V(P j)) (h₁ : b 1 ∈ V(P j)) : False := by
    fin_cases j
    · apply hbl
      rintro z (rfl | rfl)
      · exact Or.inl h₀
      · exact Or.inl h₁
    · apply hbr
      rintro z (rfl | rfl)
      · exact Or.inl h₀
      · exact Or.inl h₁
  let available (i : Fin 2) (z : V) := (∃ j : Fin 2, b i ∈ V(P j) ∧
      z ∈ ({u j.castSucc, v j.castSucc} : Set V)) ∨ (z = b i ∧ ∀ j, b i ∉ V(P j))
  have combine (e f : V) (he : available 0 e) (hf : available 1 f) :
      ∃ F : Fin 2 → Graph V (Sym2 V), S.IsOmegaPathWithEnds (F 0) e (a 0) ∧
        S.IsOmegaPathWithEnds (F 1) f (a 1) ∧ Disjoint V(F 0) V(F 1) ∧
        (∀ i, Disjoint V(F i) (V(K) ∪ V(M))) ∧
        (∀ i j, b i ∉ V(P j) → Disjoint V(F i) V(P j)) := by
    let ends : Fin 2 → V := ![e, f]
    have he' : ∀ i, available i (ends i) := by
      intro i
      fin_cases i
      · exact he
      · exact hf
    obtain ⟨F, hF, _, hdF, hFT, hdFP⟩ :=
      split_turtle_bodies_form_matching horig hP hnear hb hd (fun j h h' => hno_same j h h')
        (fun i => (hQ i).1) (fun i => (hQ i).2) hQd hPK haT hbT he'
    exact ⟨F, hF 0, hF 1, hdF, hFT, hdFP⟩
  have normal {e f : V} (he : available 0 e) (hf : available 1 f)
      (horder : S.Ω.IsClockwiseSeq [e, f, u 2, a 0, x, y, a 1, v 2]) :
      IsMinor (clique 6) G := by
    obtain ⟨F, hF₀, hF₁, hdF, hFT, _⟩ := combine e f he hf
    exact hgrid hs₁ hSG hcomp hn (Or.inl horder) hF₀ hF₁ hK.1 hM.1 hdF
      ((hFT 0).mono_right subset_union_left) ((hFT 0).mono_right subset_union_right)
      ((hFT 1).mono_right subset_union_left) ((hFT 1).mono_right subset_union_right) hdKM
  have one_reverse_left {e f : V} {j : Fin 2} (he : available 0 e) (hf : available 1 f)
      (hj₀ : b 0 ∉ V(P j)) (hj₁ : b 1 ∉ V(P j))
      (horder : S.Ω.IsClockwiseSeq [f, u j.castSucc, e, v j.castSucc, u 2, a 0, x, y, a 1, v 2]) :
      IsMinor (clique 6) G := by
    obtain ⟨F, hF₀, hF₁, hdF, hFT, hdFP⟩ := combine e f he hf
    let t : Fin 10 → V := ![f, u j.castSucc, e, v j.castSucc, u 2, a 0, x, y, a 1, v 2]
    let H : Fin 5 → Graph V (Sym2 V) := ![F 1, P j, F 0, K, M]
    refine hone hs₂ hSG hcomp hn (t := t) (F := H) (Or.inl rfl) horder ?_ ?_
    · intro i
      fin_cases i
      · exact hF₁
      · exact (hP j).1
      · exact hF₀
      · exact hK.1
      · exact hM.1
    · have hF₀P := hdFP 0 j hj₀
      have hF₁P := hdFP 1 j hj₁
      have hF₀K := (hFT 0).mono_right (subset_union_left : V(K) ⊆ V(K) ∪ V(M))
      have hF₁K := (hFT 1).mono_right (subset_union_left : V(K) ⊆ V(K) ∪ V(M))
      have hF₀M := (hFT 0).mono_right (subset_union_right : V(M) ⊆ V(K) ∪ V(M))
      have hF₁M := (hFT 1).mono_right (subset_union_right : V(M) ⊆ V(K) ∪ V(M))
      have hPK' := (hPK j).mono_right (subset_union_left : V(K) ⊆ V(K) ∪ V(M))
      have hPM' := (hPK j).mono_right (subset_union_right : V(M) ⊆ V(K) ∪ V(M))
      intro i k hik
      fin_cases i <;> fin_cases k <;>
        first | exact (hik rfl).elim | exact hdF | exact hdF.symm | exact hdKM | exact hdKM.symm |
          exact hF₀P | exact hF₀P.symm | exact hF₁P | exact hF₁P.symm |
          exact hF₀K | exact hF₀K.symm | exact hF₁K | exact hF₁K.symm |
          exact hF₀M | exact hF₀M.symm | exact hF₁M | exact hF₁M.symm |
          exact hPK' | exact hPK'.symm | exact hPM' | exact hPM'.symm
  have one_reverse_right {e f : V} {j : Fin 2} (he : available 0 e) (hf : available 1 f)
      (hj₀ : b 0 ∉ V(P j)) (hj₁ : b 1 ∉ V(P j))
      (horder : S.Ω.IsClockwiseSeq [u j.castSucc, f, v j.castSucc, e, u 2, a 0, x, y, a 1, v 2]) :
      IsMinor (clique 6) G := by
    obtain ⟨F, hF₀, hF₁, hdF, hFT, hdFP⟩ := combine e f he hf
    have hrev : S.Ω.reverse.IsClockwiseSeq [v 2, a 1, y, x, a 0, u 2, e, v j.castSucc, f, u j.castSucc] :=
      clockwiseSeq_reverse_iff.mpr horder
    have hrot : S.Ω.reverse.IsClockwiseSeq [e, v j.castSucc, f, u j.castSucc, v 2, a 1, y, x, a 0, u 2] :=
      (show S.Ω.reverse.IsClockwiseSeq ([v 2, a 1, y, x, a 0, u 2] ++ [e, v j.castSucc, f, u j.castSucc])
        from hrev).append_comm
    let t : Fin 10 → V := ![e, v j.castSucc, f, u j.castSucc, v 2, a 1, y, x, a 0, u 2]
    let H : Fin 5 → Graph V (Sym2 V) := ![F 0, P j, F 1, M, K]
    refine hone hs₂ hSG hcomp hn (t := t) (F := H) (Or.inr rfl) hrot ?_ ?_
    · intro i
      fin_cases i
      · exact hF₀
      · exact reverse_path (hP j).1
      · exact hF₁
      · exact reverse_path hM.1
      · exact reverse_path hK.1
    · have hF₀P := hdFP 0 j hj₀
      have hF₁P := hdFP 1 j hj₁
      have hF₀K := (hFT 0).mono_right (subset_union_left : V(K) ⊆ V(K) ∪ V(M))
      have hF₁K := (hFT 1).mono_right (subset_union_left : V(K) ⊆ V(K) ∪ V(M))
      have hF₀M := (hFT 0).mono_right (subset_union_right : V(M) ⊆ V(K) ∪ V(M))
      have hF₁M := (hFT 1).mono_right (subset_union_right : V(M) ⊆ V(K) ∪ V(M))
      have hPK' := (hPK j).mono_right (subset_union_left : V(K) ⊆ V(K) ∪ V(M))
      have hPM' := (hPK j).mono_right (subset_union_right : V(M) ⊆ V(K) ∪ V(M))
      intro i k hik
      fin_cases i <;> fin_cases k <;>
        first | exact (hik rfl).elim | exact hdF | exact hdF.symm | exact hdKM | exact hdKM.symm |
          exact hF₀P | exact hF₀P.symm | exact hF₁P | exact hF₁P.symm |
          exact hF₀K | exact hF₀K.symm | exact hF₁K | exact hF₁K.symm |
          exact hF₀M | exact hF₀M.symm | exact hF₁M | exact hF₁M.symm |
          exact hPK' | exact hPK'.symm | exact hPM' | exact hPM'.symm
  have both_reverse {e f : V} (he : ∀ j, b 0 ∉ V(P j)) (hf : ∀ j, b 1 ∉ V(P j))
      (h₀ : e = b 0) (h₁ : f = b 1)
      (horder : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, e, u 2, a 0, x, y, a 1, v 2, f]) :
      IsMinor (clique 6) G := by
    obtain ⟨F, hF₀, hF₁, hdF, hFT, hdFP⟩ := combine e f (Or.inr ⟨h₀, he⟩) (Or.inr ⟨h₁, hf⟩)
    let t : Fin 12 → V := ![u 0, u 1, v 0, v 1, e, u 2, a 0, x, y, a 1, v 2, f]
    let H : Fin 6 → Graph V (Sym2 V) := ![P 0, P 1, F 0, K, M, F 1]
    refine hboth hs₃ hSG hcomp hn (t := t) (F := H) horder ?_ ?_
    · intro i
      fin_cases i
      · exact (hP 0).1
      · exact (hP 1).1
      · exact hF₀
      · exact hK.1
      · exact hM.1
      · exact reverse_path hF₁
    · have hF₀P₀ := hdFP 0 0 (he 0)
      have hF₀P₁ := hdFP 0 1 (he 1)
      have hF₁P₀ := hdFP 1 0 (hf 0)
      have hF₁P₁ := hdFP 1 1 (hf 1)
      have hF₀K := (hFT 0).mono_right (subset_union_left : V(K) ⊆ V(K) ∪ V(M))
      have hF₁K := (hFT 1).mono_right (subset_union_left : V(K) ⊆ V(K) ∪ V(M))
      have hF₀M := (hFT 0).mono_right (subset_union_right : V(M) ⊆ V(K) ∪ V(M))
      have hF₁M := (hFT 1).mono_right (subset_union_right : V(M) ⊆ V(K) ∪ V(M))
      have hP₀K := (hPK 0).mono_right (subset_union_left : V(K) ⊆ V(K) ∪ V(M))
      have hP₁K := (hPK 1).mono_right (subset_union_left : V(K) ⊆ V(K) ∪ V(M))
      have hP₀M := (hPK 0).mono_right (subset_union_right : V(M) ⊆ V(K) ∪ V(M))
      have hP₁M := (hPK 1).mono_right (subset_union_right : V(M) ⊆ V(K) ∪ V(M))
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact hd | exact hd.symm | exact hdF | exact hdF.symm |
          exact hdKM | exact hdKM.symm | exact hF₀P₀ | exact hF₀P₀.symm |
          exact hF₀P₁ | exact hF₀P₁.symm | exact hF₁P₀ | exact hF₁P₀.symm |
          exact hF₁P₁ | exact hF₁P₁.symm | exact hF₀K | exact hF₀K.symm |
          exact hF₁K | exact hF₁K.symm | exact hF₀M | exact hF₀M.symm |
          exact hF₁M | exact hF₁M.symm | exact hP₀K | exact hP₀K.symm |
          exact hP₁K | exact hP₁K.symm | exact hP₀M | exact hP₀M.symm |
          exact hP₁M | exact hP₁M.symm
  have central (i : Fin 2) (hoff : ∀ j, b i ∉ V(P j))
      (hslot : b i ∈ S.Ω.interval (u 0) (u 1) ∨ b i ∈ S.Ω.interval (u 1) (v 0) ∨
        b i ∈ S.Ω.interval (v 0) (v 1)) : IsMinor (clique 6) G := by
    have hbbar := body_far_end_bar_of_off_legs horig (hb i) hoff
    have hfar := body_far_end horig hP (hb i) hbbar
    have hpath : S.IsOmegaPathWithEnds (Q i) (b i) (a i) :=
      ⟨(hQ i).1.symm, fun h => Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) (hnear i)
        (h ▸ hfar), hbbar, (hnear i).1.1⟩
    have hdQP (j : Fin 2) : Disjoint V(Q i) V(P j) := by
      refine Set.disjoint_left.mpr (fun z hz hzP => ?_)
      have hPz : z ∈ V(P 0) ∪ V(P 1) := by
        fin_cases j
        · exact Or.inl hzP
        · exact Or.inr hzP
      exact Set.disjoint_left.mp (hQ i).2 ⟨hz, by
        rintro (rfl | rfl)
        · exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) (hnear i)
            (turtle_legs_far horig hP j ⟨hzP, (hnear i).1.1⟩)
        · exact hoff j hzP⟩ (Or.inl (Or.inl hPz))
    have hdQT : Disjoint V(Q i) (V(K) ∪ V(M)) := by
      refine Set.disjoint_left.mpr (fun z hz hzT => ?_)
      exact Set.disjoint_left.mp (hQ i).2 ⟨hz, by
        rintro (rfl | rfl)
        · exact haT i hzT
        · exact hbT i hzT⟩ (Or.inl (Or.inr hzT))
    fin_cases i
    · have hl : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, a 0, x] := hfull.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
      exact hcentral hs₀ hSG hcomp hn hl hslot (hP 0).1 (hP 1).1 hpath hK.1 hd
        (hdQP 0).symm ((hPK 0).mono_right subset_union_left)
        (hdQP 1).symm ((hPK 1).mono_right subset_union_left) (hdQT.mono_right subset_union_left)
    · have hr : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, y, a 1, v 2] := hfull.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
      exact hcentral hs₀ hSG hcomp hn hr hslot (hP 0).1 (hP 1).1 hpath hM.1 hd
        (hdQP 0).symm ((hPK 0).mono_right subset_union_right)
        (hdQP 1).symm ((hPK 1).mono_right subset_union_right) (hdQT.mono_right subset_union_right)
  by_cases hminor : IsMinor (clique 6) G
  · exact hminor
  have extreme (i : Fin 2) (hoff : ∀ j, b i ∉ V(P j)) :
      b i ∈ S.Ω.interval (v 2) (u 0) ∨ b i ∈ S.Ω.interval (v 1) (u 2) := by
    have ht := body_far_end horig hP (hb i) (body_far_end_bar_of_off_legs horig (hb i) hoff)
    have hne (j : Fin 2) : b i ≠ u j.castSucc ∧ b i ≠ v j.castSucc :=
      ⟨fun he => hoff j (he.symm ▸ (hP j).1.1.left_mem),
        fun he => hoff j (he.symm ▸ (hP j).1.1.right_mem)⟩
    rcases turtle_off_leg_far_slot horig ht hne with h | h | h | h | h
    · exact Or.inl h
    · exact (hminor (central i hoff (Or.inl h))).elim
    · exact (hminor (central i hoff (Or.inr (Or.inl h)))).elim
    · exact (hminor (central i hoff (Or.inr (Or.inr h)))).elim
    · exact Or.inr h
  have end_left {f : V} (hf : f ∈ S.Ω.interval (v 2) (u 0)) :
      S.Ω.IsClockwiseSeq [f, u 0, u 1, v 0, v 1, u 2, a 0, x, y, a 1, v 2] := by
    have hrot : S.Ω.IsClockwiseSeq [v 2, u 0, u 1, v 0, v 1, u 2, a 0, x, y, a 1] :=
      (show S.Ω.IsClockwiseSeq ([u 0, u 1, v 0, v 1, u 2, a 0, x, y, a 1] ++ [v 2]) from hfull).append_comm
    have hins : S.Ω.IsClockwiseSeq [v 2, f, u 0, u 1, v 0, v 1, u 2, a 0, x, y, a 1] :=
      insert_in_clockwise_gap (L := []) (R := [u 1, v 0, v 1, u 2, a 0, x, y, a 1]) hrot hf
    exact (show S.Ω.IsClockwiseSeq ([v 2] ++ [f, u 0, u 1, v 0, v 1, u 2, a 0, x, y, a 1])
      from hins).append_comm
  have end_right {e : V} (he : e ∈ S.Ω.interval (v 1) (u 2)) :
      S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, e, u 2, a 0, x, y, a 1, v 2] :=
    insert_in_clockwise_gap (L := [u 0, u 1, v 0]) (R := [a 0, x, y, a 1, v 2]) hfull he
  have end_both {e f : V} (he : e ∈ S.Ω.interval (v 1) (u 2)) (hf : f ∈ S.Ω.interval (v 2) (u 0)) :
      S.Ω.IsClockwiseSeq [f, u 0, u 1, v 0, v 1, e, u 2, a 0, x, y, a 1, v 2] :=
    insert_in_clockwise_gap (L := [f, u 0, u 1, v 0]) (R := [a 0, x, y, a 1, v 2]) (end_left hf) he
  have west (i j : Fin 2) (hi : b i ∈ V(P j)) : available i (u j.castSucc) :=
    Or.inl ⟨j, hi, Or.inl rfl⟩
  have east (i j : Fin 2) (hi : b i ∈ V(P j)) : available i (v j.castSucc) :=
    Or.inl ⟨j, hi, Or.inr rfl⟩
  by_cases hleft : ∃ j, b 0 ∈ V(P j)
  · obtain ⟨j, hj⟩ := hleft
    by_cases hright : ∃ l, b 1 ∈ V(P l)
    · obtain ⟨l, hl⟩ := hright
      refine normal (west 0 j hj) (east 1 l hl) ?_
      fin_cases j <;> fin_cases l
      · exact (hno_same 0 hj hl).elim
      · exact hfull.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
      · exact hfull.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
      · exact (hno_same 1 hj hl).elim
    · have hoff (i : Fin 2) : b 1 ∉ V(P i) := fun h => hright ⟨i, h⟩
      have hf : available 1 (b 1) := Or.inr ⟨rfl, hoff⟩
      rcases extreme 1 hoff with hl | hr
      · have horder := end_left hl
        fin_cases j
        · exact one_reverse_left (j := 1) (east 0 0 hj) hf
            (fun h => Set.disjoint_left.mp hd hj h) (hoff 1) (horder.sublist (by
              repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
        · exact one_reverse_left (j := 0) (west 0 1 hj) hf
            (fun h => Set.disjoint_left.mp hd h hj) (hoff 0) (horder.sublist (by
              repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
      · have horder := end_right hr
        refine normal (west 0 j hj) hf ?_
        fin_cases j <;> exact horder.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · have hoff₀ (i : Fin 2) : b 0 ∉ V(P i) := fun h => hleft ⟨i, h⟩
    have he : available 0 (b 0) := Or.inr ⟨rfl, hoff₀⟩
    by_cases hright : ∃ j, b 1 ∈ V(P j)
    · obtain ⟨j, hj⟩ := hright
      rcases extreme 0 hoff₀ with hl | hr
      · have horder := end_left hl
        refine normal he (east 1 j hj) ?_
        fin_cases j <;> exact horder.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
      · have horder := end_right hr
        fin_cases j
        · exact one_reverse_right (j := 1) he (east 1 0 hj)
            (hoff₀ 1) (fun h => Set.disjoint_left.mp hd hj h) (horder.sublist (by
              repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
        · exact one_reverse_right (j := 0) he (west 1 1 hj)
            (hoff₀ 0) (fun h => Set.disjoint_left.mp hd h hj) (horder.sublist (by
              repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
    · have hoff₁ (i : Fin 2) : b 1 ∉ V(P i) := fun h => hright ⟨i, h⟩
      have hf : available 1 (b 1) := Or.inr ⟨rfl, hoff₁⟩
      rcases extreme 0 hoff₀ with h₀ | h₀ <;> rcases extreme 1 hoff₁ with h₁ | h₁
      · exact (hbl (by
          rintro z (rfl | rfl)
          · exact Or.inr (Or.inr h₀)
          · exact Or.inr (Or.inr h₁))).elim
      · exact normal he hf ((end_both h₁ h₀).sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
      · exact both_reverse hoff₀ hoff₁ rfl rfl
          ((show S.Ω.IsClockwiseSeq ([b 1] ++ [u 0, u 1, v 0, v 1, b 0, u 2, a 0, x, y, a 1, v 2])
            from end_both h₀ h₁).append_comm)
      · exact (hbr (by
          rintro z (rfl | rfl)
          · exact Or.inr (Or.inr h₀)
          · exact Or.inr (Or.inr h₁))).elim

/-- With noncrossed split-neck toes, disjoint bodies either use one
neck bump or give a matching spanning the two neck bumps. -/
theorem turtle_uncrossed_neck_disjoint_bodies_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      (∃ (u v : Fin 3 → V) (P Q : Fin 2 → Graph V (Sym2 V)) (K M : Graph V (Sym2 V))
        (a b : Fin 2 → V) (x y : V),
        S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, x, y, v 2] ∧
        (∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc)) ∧
        IsBump S K (u 2) x ∧ IsBump S M y (v 2) ∧ Disjoint V(K) V(M) ∧
        (∀ i, a i ∈ S.Ω.interval (u 2) (v 2) \ closedSocietyInterval S.Ω x y) ∧
        Disjoint V(P 0) V(P 1) ∧ (∀ i, Disjoint V(P i) (V(K) ∪ V(M))) ∧
        (∀ j, b j ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2}) ∧
        ¬ ({b 0, b 1} : Set V) ⊆ V(P 0) ∪ closedSocietyInterval S.Ω (v 2) (u 0) ∧
        ¬ ({b 0, b 1} : Set V) ⊆ V(P 1) ∪ closedSocietyInterval S.Ω (v 1) (u 2) ∧
        (∀ i, IsGraphPathWithEnds S.G (Q i) (a i) (b i) ∧
          Disjoint (V(Q i) \ {a i, b i}) (V(P 0) ∪ V(P 1) ∪ (V(K) ∪ V(M)) ∪ S.Ω.bar)) ∧
        Disjoint V(Q 0) V(Q 1)) → IsMinor (clique 6) G := by
  obtain ⟨L₁, hL₁, hm₁⟩ := turtle_split_neck_same_side_minor_of_deep_nest
  obtain ⟨L₂, _, hm₂⟩ := turtle_uncrossed_neck_opposite_starts_minor_of_deep_nest
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro V _ G S S₀ N s hs hSG hcomp hn
    ⟨u, v, P, Q, K, M, a, b, x, y, hc, hP, hK, hM, hdKM, ha, hd, hPK, hb, hbl, hbr, hQ, hQd⟩
  have horig : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2] := hc.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  have hx : x ∈ S.Ω.interval (u 2) (v 2) :=
    S.Ω.mem_interval_of_lt hc (i₁ := 4) (i₂ := 5) (i₃ := 7) (by decide) (by decide) (by simp)
  have hy : y ∈ S.Ω.interval x (v 2) :=
    S.Ω.mem_interval_of_lt hc (i₁ := 5) (i₂ := 6) (i₃ := 7) (by decide) (by decide) (by simp)
  have one {R : Graph V (Sym2 V)} {z : V} (hz : z ∈ S.Ω.interval (u 2) (v 2))
      (hR : V(R) ⊆ V(K) ∪ V(M))
      (hN : (IsBump S R (u 2) z ∧ ∀ i, a i ∈ S.Ω.interval (u 2) z) ∨
        (IsBump S R z (v 2) ∧ ∀ i, a i ∈ S.Ω.interval z (v 2))) :
      IsMinor (clique 6) G := by
    refine hm₁ ((le_max_left _ _).trans hs) hSG hcomp hn
      ⟨u, v, P, Q, R, a, b, z, horig, hP, hz, hN, hd, fun i => (hPK i).mono_right hR,
        hb, hbl, hbr, fun i => ⟨(hQ i).1, ?_⟩, hQd⟩
    exact (hQ i).2.mono_right (union_subset_union_left _ (union_subset_union_right _ hR))
  rcases split_turtle_outside_slot hx hy (ha 0) with h₀ | h₀ <;>
    rcases split_turtle_outside_slot hx hy (ha 1) with h₁ | h₁
  · refine one hx subset_union_left (Or.inl ⟨hK, ?_⟩)
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  · exact hm₂ ((le_max_right _ _).trans hs) hSG hcomp hn
      ⟨u, v, P, Q, K, M, a, b, x, y, hc, hP, hK, hM, hdKM, h₀, h₁, hd, hPK, hb, hbl, hbr, hQ, hQd⟩
  · let ix : Fin 2 → Fin 2 := ![1, 0]
    refine hm₂ ((le_max_right _ _).trans hs) hSG hcomp hn
      ⟨u, v, P, Q ∘ ix, K, M, a ∘ ix, b ∘ ix, x, y, hc, hP, hK, hM, hdKM, h₁, h₀, hd, hPK,
        fun i => hb (ix i), ?_, ?_, fun i => hQ (ix i), hQd.symm⟩
    · simpa only [Function.comp_apply, ix, Matrix.cons_val_zero, Matrix.cons_val_one, pair_comm] using hbl
    · simpa only [Function.comp_apply, ix, Matrix.cons_val_zero, Matrix.cons_val_one, pair_comm] using hbr
  · refine one (S.Ω.interval_subset_interval_right hx hy) subset_union_right (Or.inr ⟨hM, ?_⟩)
    intro i
    fin_cases i
    · exact h₀
    · exact h₁

/-- Every turtle whose two body paths are disjoint forces a minor in a
sufficiently deep nest, including both cyclic orders of the split neck. -/
theorem turtle_disjoint_bodies_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      (∃ (u v : Fin 3 → V) (P Q : Fin 2 → Graph V (Sym2 V)) (K : Graph V (Sym2 V))
        (Z : Set V) (a b : Fin 2 → V),
        S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2] ∧
        (∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc)) ∧
        IsTurtleNeck S (u 2) (v 2) K Z ∧
        Disjoint V(P 0) V(P 1) ∧ (∀ i, Disjoint V(P i) V(K)) ∧
        (∀ j, b j ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2}) ∧
        ¬ ({b 0, b 1} : Set V) ⊆ V(P 0) ∪ closedSocietyInterval S.Ω (v 2) (u 0) ∧
        ¬ ({b 0, b 1} : Set V) ⊆ V(P 1) ∪ closedSocietyInterval S.Ω (v 1) (u 2) ∧
        (∀ i, a i ∈ S.Ω.interval (u 2) (v 2) \ Z ∧ IsGraphPathWithEnds S.G (Q i) (a i) (b i) ∧
          Disjoint (V(Q i) \ {a i, b i}) (V(P 0) ∪ V(P 1) ∪ V(K) ∪ S.Ω.bar)) ∧
        Disjoint V(Q 0) V(Q 1)) →
      IsMinor (clique 6) G := by
  classical
  obtain ⟨L₀, hL₀, hpath⟩ := turtle_disjoint_bodies_neck_path_minor_of_deep_nest
  obtain ⟨L₁, _, hcrossed⟩ := turtle_crossed_neck_disjoint_bodies_minor_of_deep_nest
  obtain ⟨L₂, _, huncrossed⟩ := turtle_uncrossed_neck_disjoint_bodies_minor_of_deep_nest
  refine ⟨max L₀ (max L₁ L₂), hL₀.trans (le_max_left _ _), ?_⟩
  intro V _ G S S₀ N s hs hSG hcomp hn
    ⟨u, v, P, Q, K, Z, a, b, hcw, hP, hneck, hd, hPK, hb, hbl, hbr, hQ, hQd⟩
  have huv : u 2 ≠ v 2 := (S.Ω.isClockwise3_iff.mp
    (show S.Ω.IsClockwise3 (v 1) (u 2) (v 2) from hcw.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))).2.2.1
  rcases turtle_neck_path_or_disjoint_split huv hneck with
    ⟨R, hRK, W, hWZ, hneck, hR⟩ | ⟨x, y, A, B, hx, hy, hxy, hA, hB, hAB, rfl, hZ⟩
  · refine hpath ((le_max_left _ _).trans hs) hSG hcomp hn
      ⟨u, v, P, Q, R, W, a, b, hcw, hP, hneck, hR, hd, fun i => (hPK i).mono_right hRK.vertexSet_mono,
        hb, hbl, hbr, ?_, hQd⟩
    intro i
    exact ⟨⟨(hQ i).1.1, fun h => (hQ i).1.2 (hWZ h)⟩, (hQ i).2.1,
      (hQ i).2.2.mono_right (union_subset_union_left _ (union_subset_union_right _ hRK.vertexSet_mono))⟩
  · have hB' : IsBump S B y (v 2) :=
      ⟨⟨hB.1.1.symm, hB.1.2.1.symm, hB.1.2.2.2, hB.1.2.2.1⟩, pair_comm _ _ ▸ hB.2⟩
    have hcwₓ : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, x, v 2] :=
      insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1]) (R := []) hcw hx
    rw [S.Ω.interval_eq_union_of_mem hx] at hy
    rcases hy with (hy | h) | hy
    · have horder : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, y, x, v 2] :=
        insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1]) (R := [v 2]) hcwₓ hy
      have hnot : ¬ S.Ω.IsClockwise3 (u 2) x y := by
        intro h
        have h' : S.Ω.IsClockwiseSeq [x, y, u 2] := S.Ω.isClockwise3_rotate h
        have hy' : y ∈ S.Ω.interval x (u 2) :=
          S.Ω.mem_interval_of_lt h' (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)
        exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hy hy'
      rw [ite_eq_right hnot] at hZ
      exact hcrossed ((le_max_left _ _).trans ((le_max_right _ _).trans hs)) hSG hcomp hn
        ⟨u, v, P, Q, A, B, a, b, x, y, horder, hP, hA, hB', hAB, fun i => hZ ▸ (hQ i).1,
          hd, hPK, hb, hbl, hbr, fun i => (hQ i).2, hQd⟩
    · exact (hxy h.symm).elim
    · have horder : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, x, y, v 2] :=
        insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1, u 2]) (R := []) hcwₓ hy
      have hpos : S.Ω.IsClockwise3 (u 2) x y := horder.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
      rw [ite_eq_left hpos] at hZ
      exact huncrossed ((le_max_right _ _).trans ((le_max_right _ _).trans hs)) hSG hcomp hn
        ⟨u, v, P, Q, A, B, a, b, x, y, horder, hP, hA, hB', hAB, fun i => hZ ▸ (hQ i).1,
          hd, hPK, hb, hbl, hbr, fun i => (hQ i).2, hQd⟩

/-- A neck with a single specified body start can be shortened to one bump
without changing the turtle's legs or far attachments. -/
theorem turtle_path_neck_for_one_start {V E : Type} {S : Society V E}
    {u v : Fin 3 → V} {P : Fin 2 → Graph V E} {K : Graph V E} {Z : Set V}
    {a : V} {b : Fin 2 → V}
    (hcw : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (hP : ∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc))
    (hK : IsTurtleNeck S (u 2) (v 2) K Z) (ha : a ∈ S.Ω.interval (u 2) (v 2) \ Z)
    (hb : ∀ i, b i ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2})
    (hbl : ¬ ({b 0, b 1} : Set V) ⊆ V(P 0) ∪ closedSocietyInterval S.Ω (v 2) (u 0))
    (hbr : ¬ ({b 0, b 1} : Set V) ⊆ V(P 1) ∪ closedSocietyInterval S.Ω (v 1) (u 2)) :
    ∃ (l r : Fin 3 → V) (R : Graph V E) (W : Set V),
      S.Ω.IsClockwiseSeq [l 0, l 1, r 0, r 1, l 2, r 2] ∧
      (∀ i, IsBump S (P i) (l i.castSucc) (r i.castSucc)) ∧
      IsTurtleNeck S (l 2) (r 2) R W ∧ IsBump S R (l 2) (r 2) ∧ R ≤ K ∧
      a ∈ S.Ω.interval (l 2) (r 2) \ W ∧
      (∀ i, b i ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (r 2) (l 2)) \ {l 2, r 2}) ∧
      ¬ ({b 0, b 1} : Set V) ⊆ V(P 0) ∪ closedSocietyInterval S.Ω (r 2) (l 0) ∧
      ¬ ({b 0, b 1} : Set V) ⊆ V(P 1) ∪ closedSocietyInterval S.Ω (r 1) (l 2) := by
  classical
  rcases hK with ⟨hK, _⟩ | ⟨x, y, A, B, hx, hy, hA, hB, _, rfl, hZ⟩
  · exact ⟨u, v, K, ∅, hcw, hP, Or.inl ⟨hK, rfl⟩, hK, le_rfl,
      ⟨ha.1, Set.notMem_empty _⟩, hb, hbl, hbr⟩
  have hAx : A ≤ subgraphUnion S.G A B := le_subgraphUnion_left hA.1.1.le hB.1.1.le
  have hBy : B ≤ subgraphUnion S.G A B := le_subgraphUnion_right hA.1.1.le hB.1.1.le
  have hB' : IsBump S B y (v 2) :=
    ⟨⟨hB.1.1.symm, hB.1.2.1.symm, hB.1.2.2.2, hB.1.2.2.1⟩, pair_comm _ _ ▸ hB.2⟩
  by_cases hxv : x = v 2
  · subst x
    exact ⟨u, v, A, ∅, hcw, hP, Or.inl ⟨hA, rfl⟩, hA, hAx,
      ⟨ha.1, Set.notMem_empty _⟩, hb, hbl, hbr⟩
  by_cases hyu : y = u 2
  · subst y
    exact ⟨u, v, B, ∅, hcw, hP, Or.inl ⟨hB', rfl⟩, hB', hBy,
      ⟨ha.1, Set.notMem_empty _⟩, hb, hbl, hbr⟩
  have hx' : x ∈ S.Ω.interval (u 2) (v 2) := by
    rcases hx with (he | he) | hi
    · exact (hA.1.2.1 he.symm).elim
    · exact (hxv he).elim
    · exact hi
  have hy' : y ∈ S.Ω.interval (u 2) (v 2) := by
    rcases hy with (he | he) | hi
    · exact (hyu he).elim
    · exact (hB.1.2.1 he.symm).elim
    · exact hi
  have hspan : Z = if x = y then {x} else
      if S.Ω.IsClockwise3 (u 2) x y then closedSocietyInterval S.Ω x y
      else closedSocietyInterval S.Ω y x := by
    simpa only [hA.1.2.1.symm, hB.1.2.1.symm, false_or, or_false] using hZ
  have ha' := ha.1
  rw [S.Ω.interval_eq_union_of_mem hx'] at ha'
  rcases ha' with (ha' | he) | ha'
  · obtain ⟨⟨hb', hl⟩, _⟩ := turtle_attachments_after_neck_end_replacement hcw hP hx' hb hbl hbr
    have hc : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, x, v 2] :=
      insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1]) (R := []) hcw hx'
    refine ⟨u, ![v 0, v 1, x], A, ∅, hc.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil),
      ?_, Or.inl ⟨hA, rfl⟩, hA, hAx, ⟨ha', Set.notMem_empty _⟩, hb', hl, hbr⟩
    intro i
    fin_cases i <;> exact hP _
  · apply (ha.2 _).elim
    rw [hspan]
    split
    · exact he
    · split <;> simp [closedSocietyInterval, mem_singleton_iff.mp he]
  have hyx := hy'
  rw [S.Ω.interval_eq_union_of_mem hx'] at hyx
  have hright : a ∈ S.Ω.interval y (v 2) := by
    rcases hyx with (hyx | he) | hyx
    · have hxc : x ∈ S.Ω.interval y (v 2) := by
        rw [S.Ω.interval_eq_union_of_mem hy'] at hx'
        rcases hx' with (hx | he) | hx
        · exact (Set.disjoint_left.mp (S.Ω.disjoint_interval_swap x y)
            (S.Ω.mem_interval_rotate_right hyx) (S.Ω.mem_interval_rotate_right hx)).elim
        · exact (hyx.1.2 (Or.inr (mem_singleton_iff.mp he).symm)).elim
        · exact hx
      exact S.Ω.interval_subset_interval_right hxc ha'
    · exact (mem_singleton_iff.mp he).symm ▸ ha'
    · have hx_y : S.Ω.IsClockwise3 (u 2) x y := by
        have h1 : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, x, v 2] :=
          insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1]) (R := []) hcw hx'
        have h2 : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, x, y, v 2] :=
          insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1, u 2]) (R := []) h1 hyx
        exact h2.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
      have hxy : x ≠ y := (S.Ω.isClockwise3_iff.mp hx_y).2.2.1
      rw [S.Ω.interval_eq_union_of_mem hyx] at ha'
      rcases ha' with (ha' | he) | ha'
      · exact (ha.2 (by rw [hspan, ite_eq_right hxy, ite_eq_left hx_y]; exact Or.inr ha')).elim
      · exact (ha.2 (by rw [hspan, ite_eq_right hxy, ite_eq_left hx_y]; exact Or.inl (Or.inr he))).elim
      · exact ha'
  obtain ⟨_, ⟨hb', hr⟩⟩ := turtle_attachments_after_neck_end_replacement hcw hP hy' hb hbl hbr
  have hc : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, y, v 2] :=
    insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1]) (R := []) hcw hy'
  refine ⟨![u 0, u 1, y], v, B, ∅, hc.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil),
    ?_, Or.inl ⟨hB', rfl⟩, hB', hBy, ⟨hright, Set.notMem_empty _⟩, hb', hbl, hr⟩
  intro i
  fin_cases i <;> exact hP _

/-- If the bodies meet, the trimmed fork has only one start on the
neck interval. It therefore admits a path neck, including when the
original neck consisted of two bumps with different inner ends. -/
theorem turtle_fork_with_path_neck_of_intersection {V E : Type} {S : Society V E}
    {u v : Fin 3 → V} {P Q : Fin 2 → Graph V E} {K : Graph V E} {Z : Set V}
    {a b : Fin 2 → V}
    (hcw : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (hP : ∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc))
    (hK : IsTurtleNeck S (u 2) (v 2) K Z)
    (hb : ∀ i, b i ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2})
    (hbl : ¬ ({b 0, b 1} : Set V) ⊆ V(P 0) ∪ closedSocietyInterval S.Ω (v 2) (u 0))
    (hbr : ¬ ({b 0, b 1} : Set V) ⊆ V(P 1) ∪ closedSocietyInterval S.Ω (v 1) (u 2))
    (hbne : b 0 ≠ b 1) (ha : ∀ i, a i ∈ S.Ω.interval (u 2) (v 2) \ Z)
    (hQ : ∀ i, IsGraphPathWithEnds S.G (Q i) (a i) (b i))
    (hQi : ∀ i, Disjoint (V(Q i) \ {a i, b i}) (V(P 0) ∪ V(P 1) ∪ V(K) ∪ S.Ω.bar))
    (hmeet : (V(Q 0) ∩ V(Q 1)).Nonempty) :
    ∃ (l r : Fin 3 → V) (R : Graph V E) (W : Set V) (w : V) (A B C : Graph V E),
      S.Ω.IsClockwiseSeq [l 0, l 1, r 0, r 1, l 2, r 2] ∧
      (∀ i, IsBump S (P i) (l i.castSucc) (r i.castSucc)) ∧
      IsTurtleNeck S (l 2) (r 2) R W ∧ IsBump S R (l 2) (r 2) ∧ R ≤ K ∧
      a 1 ∈ S.Ω.interval (l 2) (r 2) \ W ∧
      (∀ i, b i ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (r 2) (l 2)) \ {l 2, r 2}) ∧
      ¬ ({b 0, b 1} : Set V) ⊆ V(P 0) ∪ closedSocietyInterval S.Ω (r 2) (l 0) ∧
      ¬ ({b 0, b 1} : Set V) ⊆ V(P 1) ∪ closedSocietyInterval S.Ω (r 1) (l 2) ∧
      A ≤ Q 1 ∧ B ≤ Q 0 ∧ C ≤ Q 1 ∧
      IsGraphPathWithEnds S.G A w (a 1) ∧ IsGraphPathWithEnds S.G B w (b 0) ∧
      IsGraphPathWithEnds S.G C w (b 1) ∧ w ≠ b 0 ∧ w ≠ b 1 ∧
      V(A) ∩ V(B) = {w} ∧ V(A) ∩ V(C) = {w} ∧ V(B) ∩ V(C) = {w} := by
  obtain ⟨l, r, R, W, hc, hP', hR, hpath, hRK, ha', hb', hbl', hbr'⟩ :=
    turtle_path_neck_for_one_start hcw hP hK (ha 1) hb hbl hbr
  obtain ⟨w, A, B, C, hfork⟩ := turtle_body_fork_of_intersection hcw hP
    (fun i => (ha i).1) (fun i => (hb i).1) hbne hQ hQi hmeet
  exact ⟨l, r, R, W, w, A, B, C, hc, hP', hR, hpath, hRK, ha', hb', hbl', hbr', hfork⟩

end Paper2.ExtLinkages
