module

public import Paper2.ExtLinkages.Turtle
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section4b
import GraphMinor.GM09.Section10e

/-! A turtle with a path for its neck and disjoint bodies becomes a
matching of boundary paths when exactly one body reaches a leg. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor.GM09

private theorem one_leg_matching_minor :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ}
      {f r g u v p q t : V} {J A K B : Graph V (Sym2 V)},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      S.Ω.IsClockwiseSeq [f, r, g, u, v] →
      p ∈ S.Ω.interval u v → q ∈ S.Ω.interval u v → t ∈ S.Ω.interval v u →
      t ≠ f → t ≠ r → t ≠ g →
      S.IsOmegaPathWithEnds J f g → S.IsOmegaPathWithEnds A r p →
      S.IsOmegaPathWithEnds K u v → S.IsOmegaPathWithEnds B t q →
      Disjoint V(J) V(A) → Disjoint V(J) V(K) → Disjoint V(J) V(B) →
      Disjoint V(A) V(K) → Disjoint V(A) V(B) → Disjoint V(K) V(B) →
      IsMinor (clique 6) G := by
  obtain ⟨L₁, hL₁, hthree⟩ := three_crossed_paths_minor_of_deep_nest
  obtain ⟨L₂, _, hgrid⟩ := gridlet_minor_of_deep_nest
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro V _ G S S₀ N s f r g u v p q t J A K B hs hSG hcomp hn hz hp hq ht
    htf htr htg hJ hA hK hB hJA hJK hJB hAK hAB hKB
  have triple {e₀ e₁ e₂ d₀ d₁ d₂ : V} {F₀ F₁ F₂ : Graph V (Sym2 V)}
      (hc : S.Ω.IsClockwiseSeq [e₀, e₁, e₂, d₀, d₁, d₂])
      (h₀ : S.IsOmegaPathWithEnds F₀ e₀ d₀)
      (h₁ : S.IsOmegaPathWithEnds F₁ e₁ d₁)
      (h₂ : S.IsOmegaPathWithEnds F₂ e₂ d₂)
      (hd₀₁ : Disjoint V(F₀) V(F₁)) (hd₀₂ : Disjoint V(F₀) V(F₂))
      (hd₁₂ : Disjoint V(F₁) V(F₂)) : IsMinor (clique 6) G := by
    let x : Fin 3 → V := ![e₀, e₁, e₂]
    let y : Fin 3 → V := ![d₀, d₁, d₂]
    let F : Fin 3 → Graph V (Sym2 V) := ![F₀, F₁, F₂]
    have hF : ∀ i, S.IsOmegaPathWithEnds (F i) (x i) (y i) := by
      intro i
      fin_cases i <;> assumption
    refine hthree x y ((le_max_left _ _).trans hs) hSG hcomp hn
      (fun i => hcomp.2.1.symm ▸ (hF i).2.2.1) (fun i => hcomp.2.1.symm ▸ (hF i).2.2.2)
      (fun i => (hF i).2.1) (hcomp.2.1.symm ▸ three_crossings_of_clockwise (a := x) (b := y) hc)
      ⟨F, fun i => (hF i).1, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact hd₀₁ | exact hd₀₁.symm | exact hd₀₂ |
        exact hd₀₂.symm | exact hd₁₂ | exact hd₁₂.symm
  have grid (x y : Fin 4 → V) (F : Fin 4 → Graph V (Sym2 V))
      (hc : S.Ω.IsClockwiseSeq [x 0, x 1, x 2, y 1, x 3, y 0, y 3, y 2] ∨
        S.Ω.IsClockwiseSeq [x 0, x 1, x 2, x 3, y 1, y 0, y 3, y 2])
      (hF : ∀ i, S.IsOmegaPathWithEnds (F i) (x i) (y i))
      (hd : Pairwise fun i j => Disjoint V(F i) V(F j)) : IsMinor (clique 6) G :=
    hgrid x y F ((le_max_right _ _).trans hs) hSG hcomp hn
      (hc.elim Or.inl (fun h => Or.inr (Or.inl h))) hF
      (fun i j hij w hw => (Set.disjoint_left.mp (hd hij) hw.1 hw.2).elim)
  have hpq : p ≠ q := fun h =>
    Set.disjoint_left.mp hAB hA.1.right_mem (h ▸ hB.1.right_mem)
  have hf : f ∈ S.Ω.interval v u := by
    have hrot : S.Ω.IsClockwiseSeq [v, f, r, g, u] :=
      (show S.Ω.IsClockwiseSeq ([f, r, g, u] ++ [v]) from hz).append_comm
    exact S.Ω.mem_interval_of_lt hrot (i₁ := 0) (i₂ := 1) (i₃ := 4)
      (by decide) (by decide) (by simp)
  have hr : r ∈ S.Ω.interval f u :=
    S.Ω.mem_interval_of_lt hz (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
  have hg : g ∈ S.Ω.interval r u :=
    S.Ω.mem_interval_of_lt hz (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
  have slot : t ∈ S.Ω.interval v f ∨ t ∈ S.Ω.interval f r ∨
      t ∈ S.Ω.interval r g ∨ t ∈ S.Ω.interval g u := by
    rw [S.Ω.interval_eq_union_of_mem hf, S.Ω.interval_eq_union_of_mem hr,
      S.Ω.interval_eq_union_of_mem hg] at ht
    rcases ht with (h | h) | ((h | h) | ((h | h) | h))
    · exact Or.inl h
    · exact (htf h).elim
    · exact Or.inr (Or.inl h)
    · exact (htr h).elim
    · exact Or.inr (Or.inr (Or.inl h))
    · exact (htg h).elim
    · exact Or.inr (Or.inr (Or.inr h))
  have hzp : S.Ω.IsClockwiseSeq [f, r, g, u, p, v] :=
    insert_in_clockwise_gap (L := [f, r, g]) (R := []) hz hp
  have near : S.Ω.IsClockwiseSeq [f, r, g, u, p, q, v] ∨
      S.Ω.IsClockwiseSeq [f, r, g, u, q, p, v] := by
    rw [S.Ω.interval_eq_union_of_mem hp] at hq
    rcases hq with (h | h) | h
    · exact Or.inr (insert_in_clockwise_gap (L := [f, r, g]) (R := [v]) hzp h)
    · exact (hpq h.symm).elim
    · exact Or.inl (insert_in_clockwise_gap (L := [f, r, g, u]) (R := []) hzp h)
  have before_f {a b : V} (hc : S.Ω.IsClockwiseSeq [f, r, g, u, a, b, v])
      (ht' : t ∈ S.Ω.interval v f) : S.Ω.IsClockwiseSeq [t, f, r, g, u, a, b, v] := by
    have hrot : S.Ω.IsClockwiseSeq [v, f, r, g, u, a, b] :=
      (show S.Ω.IsClockwiseSeq ([f, r, g, u, a, b] ++ [v]) from hc).append_comm
    have hi : S.Ω.IsClockwiseSeq [v, t, f, r, g, u, a, b] :=
      insert_in_clockwise_gap (L := []) (R := [r, g, u, a, b]) hrot ht'
    exact (show S.Ω.IsClockwiseSeq ([v] ++ [t, f, r, g, u, a, b]) from hi).append_comm
  rcases slot with ht' | ht' | ht' | ht' <;> rcases near with hc | hc
  · have hall := before_f hc ht'
    have hrot : S.Ω.IsClockwiseSeq [p, q, v, t, f, r, g, u] :=
      (show S.Ω.IsClockwiseSeq ([t, f, r, g, u] ++ [p, q, v]) from hall).append_comm
    refine grid ![p, q, v, f] ![r, t, u, g] ![A, B, K, J] (Or.inl hrot) ?_ ?_
    · intro i
      fin_cases i
      · exact ⟨hA.1.symm, hA.2.1.symm, hA.2.2.2, hA.2.2.1⟩
      · exact ⟨hB.1.symm, hB.2.1.symm, hB.2.2.2, hB.2.2.1⟩
      · exact ⟨hK.1.symm, hK.2.1.symm, hK.2.2.2, hK.2.2.1⟩
      · exact hJ
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact hJA | exact hJA.symm | exact hJK | exact hJK.symm |
          exact hJB | exact hJB.symm | exact hAK | exact hAK.symm | exact hAB | exact hAB.symm |
          exact hKB | exact hKB.symm
  · have hall := before_f hc ht'
    have hcut : S.Ω.IsClockwiseSeq [t, r, u, q, p, v] := hall.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    exact triple hcut hB hA hK hAB.symm hKB.symm hAK
  · have hall : S.Ω.IsClockwiseSeq [f, t, r, g, u, p, q, v] :=
      insert_in_clockwise_gap (L := []) (R := [g, u, p, q, v]) hc ht'
    have hrot : S.Ω.IsClockwiseSeq [t, r, g, u, p, q, v, f] :=
      (show S.Ω.IsClockwiseSeq ([f] ++ [t, r, g, u, p, q, v]) from hall).append_comm
    refine grid ![t, r, g, u] ![q, p, f, v] ![B, A, J, K] (Or.inr hrot) ?_ ?_
    · intro i
      fin_cases i
      · exact hB
      · exact hA
      · exact ⟨hJ.1.symm, hJ.2.1.symm, hJ.2.2.2, hJ.2.2.1⟩
      · exact hK
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact hJA | exact hJA.symm | exact hJK | exact hJK.symm |
          exact hJB | exact hJB.symm | exact hAK | exact hAK.symm | exact hAB | exact hAB.symm |
          exact hKB | exact hKB.symm
  · have hall : S.Ω.IsClockwiseSeq [f, t, r, g, u, q, p, v] :=
      insert_in_clockwise_gap (L := []) (R := [g, u, q, p, v]) hc ht'
    have hcut : S.Ω.IsClockwiseSeq [t, r, u, q, p, v] := hall.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    exact triple hcut hB hA hK hAB.symm hKB.symm hAK
  · have hall : S.Ω.IsClockwiseSeq [f, r, t, g, u, p, q, v] :=
      insert_in_clockwise_gap (L := [f]) (R := [u, p, q, v]) hc ht'
    have hcut : S.Ω.IsClockwiseSeq [r, t, u, p, q, v] := hall.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    exact triple hcut hA hB hK hAB hAK hKB.symm
  · have hall : S.Ω.IsClockwiseSeq [f, r, t, g, u, q, p, v] :=
      insert_in_clockwise_gap (L := [f]) (R := [u, q, p, v]) hc ht'
    have hrot : S.Ω.IsClockwiseSeq [r, t, g, u, q, p, v, f] :=
      (show S.Ω.IsClockwiseSeq ([f] ++ [r, t, g, u, q, p, v]) from hall).append_comm
    refine grid ![r, t, g, u] ![p, q, f, v] ![A, B, J, K] (Or.inr hrot) ?_ ?_
    · intro i
      fin_cases i
      · exact hA
      · exact hB
      · exact ⟨hJ.1.symm, hJ.2.1.symm, hJ.2.2.2, hJ.2.2.1⟩
      · exact hK
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact hJA | exact hJA.symm | exact hJK | exact hJK.symm |
          exact hJB | exact hJB.symm | exact hAK | exact hAK.symm | exact hAB | exact hAB.symm |
          exact hKB | exact hKB.symm
  · have hall : S.Ω.IsClockwiseSeq [f, r, g, t, u, p, q, v] :=
      insert_in_clockwise_gap (L := [f, r]) (R := [p, q, v]) hc ht'
    have hcut : S.Ω.IsClockwiseSeq [r, t, u, p, q, v] := hall.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    exact triple hcut hA hB hK hAB hAK hKB.symm
  · have hall : S.Ω.IsClockwiseSeq [f, r, g, t, u, q, p, v] :=
      insert_in_clockwise_gap (L := [f, r]) (R := [q, p, v]) hc ht'
    have hrot : S.Ω.IsClockwiseSeq [v, f, r, g, t, u, q, p] :=
      (show S.Ω.IsClockwiseSeq ([f, r, g, t, u, q, p] ++ [v]) from hall).append_comm
    refine grid ![v, f, r, t] ![u, g, p, q] ![K, J, A, B] (Or.inl hrot) ?_ ?_
    · intro i
      fin_cases i
      · exact ⟨hK.1.symm, hK.2.1.symm, hK.2.2.2, hK.2.2.1⟩
      · exact hJ
      · exact hA
      · exact hB
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact hJA | exact hJA.symm | exact hJK | exact hJK.symm |
          exact hJB | exact hJB.symm | exact hAK | exact hAK.symm | exact hAB | exact hAB.symm |
          exact hKB | exact hKB.symm


/-- The neck's boundary contacts lie in the near interval. The contacts
other than its two outer ends are excluded as body starts. -/
private theorem turtle_neck_boundary {V E : Type} {S : Society V E} {K : Graph V E}
    {u v w : V} {Z : Set V} (hK : IsTurtleNeck S u v K Z) (hw : w ∈ V(K) ∩ S.Ω.bar) :
    w ∈ closedSocietyInterval S.Ω u v ∧ (w = u ∨ w = v ∨ w ∈ Z) := by
  rcases hK with ⟨hk, _⟩ | ⟨x, y, R, T, hx, hy, hR, hT, _, rfl, hZ⟩
  · exact ⟨Or.inl (hk.2 hw), (hk.2 hw).elim Or.inl (fun h => Or.inr (Or.inl h))⟩
  · have hxZ : x ∈ Z := by
      rw [hZ]
      by_cases he : x = y
      · simp [he]
      · rw [ite_eq_right he]
        split <;> simp [closedSocietyInterval]
    have hyZ : y ∈ Z := by
      rw [hZ]
      by_cases he : x = y
      · simp [he]
      · rw [ite_eq_right he]
        split <;> simp [closedSocietyInterval]
    rw [vertexSet_subgraphUnion] at hw
    rcases hw.1 with ha | hb
    · rcases hR.2 ⟨ha, hw.2⟩ with rfl | rfl
      · exact ⟨Or.inl (Or.inl rfl), Or.inl rfl⟩
      · exact ⟨hx, Or.inr (Or.inr hxZ)⟩
    · rcases hT.2 ⟨hb, hw.2⟩ with rfl | rfl
      · exact ⟨Or.inl (Or.inr rfl), Or.inr (Or.inl rfl)⟩
      · exact ⟨hy, Or.inr (Or.inr hyZ)⟩

/-- With disjoint body paths and a path through the neck, a turtle with
one body end on a leg and the other off both legs forces a minor in a
sufficiently deep nest. The attached body may use either leg. -/
theorem turtle_one_leg_one_boundary_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      (∃ (u v : Fin 3 → V) (P : Fin 2 → Graph V (Sym2 V))
        (K Q B : Graph V (Sym2 V)) (Z : Set V) (p q c t : V),
        S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2] ∧
        (∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc)) ∧
        IsTurtleNeck S (u 2) (v 2) K Z ∧ IsGraphPathWithEnds S.G K (u 2) (v 2) ∧
        Disjoint V(P 0) V(P 1) ∧ (∀ i, Disjoint V(P i) V(K)) ∧
        p ∈ S.Ω.interval (u 2) (v 2) \ Z ∧ q ∈ S.Ω.interval (u 2) (v 2) \ Z ∧
        (∃ i, c ∈ V(P i)) ∧ (∀ i, t ∉ V(P i)) ∧
        t ∈ closedSocietyInterval S.Ω (v 2) (u 2) \ {u 2, v 2} ∧
        IsGraphPathWithEnds S.G Q p c ∧ IsGraphPathWithEnds S.G B q t ∧ Disjoint V(Q) V(B) ∧
        Disjoint (V(Q) \ {p, c}) (V(P 0) ∪ V(P 1) ∪ V(K) ∪ S.Ω.bar) ∧
        Disjoint (V(B) \ {q, t}) (V(P 0) ∪ V(P 1) ∪ V(K) ∪ S.Ω.bar)) →
      IsMinor (clique 6) G := by
  obtain ⟨L, hL, hminor⟩ := one_leg_matching_minor
  refine ⟨L, hL, ?_⟩
  intro V _ G S S₀ N s hs hSG hcomp hn
    ⟨u, v, P, K, Q, B, Z, p, q, c, t, hcw, hP, hneck, hK, hPd, hPK, hp, hq,
      ⟨i, hci⟩, htoff, ht, hQ, hB, hQB, hQi, hBi⟩
  have ht' : t ∈ S.Ω.interval (v 2) (u 2) := by
    rcases ht.1 with (h | h) | h
    · exact (ht.2 (Or.inr h)).elim
    · exact (ht.2 (Or.inl h)).elim
    · exact h
  have start_avoids_legs {a : V} (ha : a ∈ S.Ω.interval (u 2) (v 2)) (j : Fin 2) :
      a ∉ V(P j) := by
    intro h
    have ho : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, a, v 2] :=
      insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1]) (R := []) hcw ha
    rcases (hP j).2 ⟨h, ha.1.1⟩ with he | he
    · have hl : ([u j.castSucc, a] : List V).Sublist [u 0, u 1, v 0, v 1, u 2, a, v 2] := by
        fin_cases j <;>
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
      exact (show u j.castSucc ≠ a from by simpa using (ho.sublist hl).1) he.symm
    · have hl : ([v j.castSucc, a] : List V).Sublist [u 0, u 1, v 0, v 1, u 2, a, v 2] := by
        fin_cases j <;>
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
      exact (show v j.castSucc ≠ a from by simpa using (ho.sublist hl).1) he.symm
  have start_avoids_neck {a : V} (ha : a ∈ S.Ω.interval (u 2) (v 2) \ Z) :
      a ∉ V(K) := by
    intro h
    rcases (turtle_neck_boundary hneck ⟨h, ha.1.1.1⟩).2 with h | h | h
    · exact ha.1.1.2 (Or.inl h)
    · exact ha.1.1.2 (Or.inr h)
    · exact ha.2 h
  have t_avoids_neck : t ∉ V(K) := by
    intro h
    rcases (turtle_neck_boundary hneck ⟨h, ht'.1.1⟩).1 with (h | h) | h
    · exact ht.2 (Or.inl h)
    · exact ht.2 (Or.inr h)
    · exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap (v 2) (u 2)) ht' h
  have hBd (j : Fin 2) : Disjoint V(B) V(P j) := by
    refine Set.disjoint_left.mpr (fun x hx hxp => ?_)
    have hlegs : x ∈ V(P 0) ∪ V(P 1) := by
      fin_cases j
      · exact Or.inl hxp
      · exact Or.inr hxp
    refine Set.disjoint_left.mp hBi ⟨hx, ?_⟩ (Or.inl (Or.inl hlegs))
    rintro (rfl | rfl)
    · exact start_avoids_legs hq.1 j hxp
    · exact htoff j hxp
  have hKB : Disjoint V(K) V(B) := by
    refine Set.disjoint_left.mpr (fun x hx hxB => Set.disjoint_left.mp hBi ⟨hxB, ?_⟩ (Or.inl (Or.inr hx)))
    rintro (rfl | rfl)
    · exact start_avoids_neck hq hx
    · exact t_avoids_neck hx
  have hQK : Disjoint V(Q) V(K) := by
    refine Set.disjoint_left.mpr (fun x hx hxK => Set.disjoint_left.mp hQi ⟨hx, ?_⟩ (Or.inl (Or.inr hxK)))
    rintro (rfl | rfl)
    · exact start_avoids_neck hp hxK
    · exact Set.disjoint_left.mp (hPK i) hci hxK
  have hQshare : V(Q) ∩ V(P i) = {c} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hQ.right_mem, hci⟩)
    rintro x ⟨hx, hxP⟩
    by_contra hne
    apply Set.disjoint_left.mp hQi ⟨hx, ?_⟩ (Or.inl (Or.inl ?_))
    · rintro (rfl | he)
      · exact start_avoids_legs hp.1 i hxP
      · exact hne he
    · fin_cases i
      · exact Or.inl hxP
      · exact Or.inr hxP
  have hB' : S.IsOmegaPathWithEnds B t q :=
    ⟨hB.symm, fun h => Set.disjoint_left.mp (S.Ω.disjoint_interval_swap (v 2) (u 2)) ht' (h.symm ▸ hq.1),
      ht'.1.1, hq.1.1.1⟩
  have hK' : S.IsOmegaPathWithEnds K (u 2) (v 2) :=
    ⟨hK, by
      have hl : ([u 2, v 2] : List V).Sublist [u 0, u 1, v 0, v 1, u 2, v 2] := by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
      simpa using (hcw.sublist hl).1,
      hcw.2.1 _ (by simp), hcw.2.1 _ (by simp)⟩
  have pack (j : Fin 2) (hij : Disjoint V(P i) V(P j))
      {r : V} (hr : r ∈ V(P i)) (hrbar : r ∈ S.Ω.bar)
      (hcw' : S.Ω.IsClockwiseSeq [u j.castSucc, r, v j.castSucc, u 2, v 2]) :
      IsMinor (clique 6) G := by
    obtain ⟨R, hRP, _, hR⟩ := (hP i).1.1.exists_subpath hr hci
    have hrq : V(R) ∩ V(Q) = {c} :=
      subset_antisymm
        (fun x hx => hQshare.subset ⟨hx.2, hRP.vertexSet_mono hx.1⟩)
        (singleton_subset_iff.mpr ⟨hR.right_mem, hQ.right_mem⟩)
    let A := subgraphUnion S.G R Q
    have hA : IsGraphPathWithEnds S.G A r p :=
      hR.subgraphUnion hQ.symm hrq
    have hA' : S.IsOmegaPathWithEnds A r p :=
      ⟨hA, fun he => start_avoids_legs hp.1 i (he ▸ hr), hrbar, hp.1.1.1⟩
    have hQj : Disjoint V(Q) V(P j) := by
      refine Set.disjoint_left.mpr (fun x hx hxj => ?_)
      have hlegs : x ∈ V(P 0) ∪ V(P 1) := by
        fin_cases j
        · exact Or.inl hxj
        · exact Or.inr hxj
      refine Set.disjoint_left.mp hQi ⟨hx, ?_⟩ (Or.inl (Or.inl hlegs))
      rintro (rfl | rfl)
      · exact start_avoids_legs hp.1 j hxj
      · exact Set.disjoint_left.mp hij hci hxj
    exact hminor hs hSG hcomp hn hcw' hp.1 hq.1 ht'
      (fun he => htoff j (he.symm ▸ (hP j).1.1.left_mem))
      (fun he => htoff i (he.symm ▸ hr))
      (fun he => htoff j (he.symm ▸ (hP j).1.1.right_mem))
      (hP j).1 hA' hK' hB'
      (disjoint_union_right.mpr ⟨hij.symm.mono_right hRP.vertexSet_mono, hQj.symm⟩)
      (hPK j) (hBd j).symm
      (disjoint_union_left.mpr ⟨(hPK i).mono_left hRP.vertexSet_mono, hQK⟩)
      (disjoint_union_left.mpr ⟨(hBd i).symm.mono_left hRP.vertexSet_mono, hQB⟩)
      hKB
  fin_cases i
  · apply pack 1 hPd (r := v 0) (hP 0).1.1.right_mem (hP 0).1.2.2.2
    exact hcw.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · apply pack 0 hPd.symm (r := u 1) (hP 1).1.1.left_mem (hP 1).1.2.2.1
    exact hcw.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)

end Paper2.ExtLinkages
