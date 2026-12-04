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


private noncomputable def boundaryTurtleLabels : Fin 5 ⊕ Fin 5 ≃ Fin 10 :=
  Equiv.ofBijective (Sum.elim ![1, 2, 6, 8, 7] ![3, 4, 9, 0, 5]) (by
    unfold Function.Bijective Function.Injective Function.Surjective
    decide)

private theorem turtle_boundary_end_slot {V : Type} {Ω : CyclicPerm V}
    {u v : Fin 3 → V} {t : V}
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (ht : t ∈ Ω.interval (v 2) (u 2))
    (hne : ∀ j : Fin 2, t ≠ u j.castSucc ∧ t ≠ v j.castSucc) :
    t ∈ Ω.interval (v 2) (u 0) ∨
    (∃ j : Fin 2, Ω.IsClockwiseSeq [u j.castSucc, t, v j.castSucc, u 2, v 2]) ∨
    t ∈ Ω.interval (v 1) (u 2) := by
  have hrot : Ω.IsClockwiseSeq [v 2, u 0, u 1, v 0, v 1, u 2] :=
    (show Ω.IsClockwiseSeq ([u 0, u 1, v 0, v 1, u 2] ++ [v 2]) from hcw).append_comm
  have hm₀ : u 0 ∈ Ω.interval (v 2) (u 2) :=
    Ω.mem_interval_of_lt hrot (i₁ := 0) (i₂ := 1) (i₃ := 5) (by decide) (by decide) (by simp)
  have hm₁ : u 1 ∈ Ω.interval (u 0) (u 2) :=
    Ω.mem_interval_of_lt hcw (i₁ := 0) (i₂ := 1) (i₃ := 4) (by decide) (by decide) (by simp)
  have hm₂ : v 0 ∈ Ω.interval (u 1) (u 2) :=
    Ω.mem_interval_of_lt hcw (i₁ := 1) (i₂ := 2) (i₃ := 4) (by decide) (by decide) (by simp)
  have hm₃ : v 1 ∈ Ω.interval (v 0) (u 2) :=
    Ω.mem_interval_of_lt hcw (i₁ := 2) (i₂ := 3) (i₃ := 4) (by decide) (by decide) (by simp)
  rw [Ω.interval_eq_union_of_mem hm₀, Ω.interval_eq_union_of_mem hm₁,
    Ω.interval_eq_union_of_mem hm₂, Ω.interval_eq_union_of_mem hm₃] at ht
  rcases ht with (h | h) | ((h | h) | ((h | h) | ((h | h) | h)))
  · exact Or.inl h
  · exact ((hne 0).1 h).elim
  · have hz : Ω.IsClockwiseSeq [u 0, t, u 1, v 0, v 1, u 2, v 2] :=
      insert_in_clockwise_gap (L := []) (R := [v 0, v 1, u 2, v 2]) hcw h
    refine Or.inr (Or.inl ⟨0, hz.sublist ?_⟩)
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
  · exact ((hne 1).1 h).elim
  · have hz : Ω.IsClockwiseSeq [u 0, u 1, t, v 0, v 1, u 2, v 2] :=
      insert_in_clockwise_gap (L := [u 0]) (R := [v 1, u 2, v 2]) hcw h
    refine Or.inr (Or.inl ⟨0, hz.sublist ?_⟩)
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
  · exact ((hne 0).2 h).elim
  · have hz : Ω.IsClockwiseSeq [u 0, u 1, v 0, t, v 1, u 2, v 2] :=
      insert_in_clockwise_gap (L := [u 0, u 1]) (R := [u 2, v 2]) hcw h
    refine Or.inr (Or.inl ⟨1, hz.sublist ?_⟩)
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
  · exact ((hne 1).2 h).elim
  · exact Or.inr (Or.inr h)

/-- A turtle with a path through the neck and vertex-disjoint bodies
whose two ends are off both legs forces a minor in a deep nest. -/
theorem turtle_boundary_ends_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      (∃ (u v : Fin 3 → V) (P Q : Fin 2 → Graph V (Sym2 V)) (K : Graph V (Sym2 V))
        (Z : Set V) (a b : Fin 2 → V),
        S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2] ∧
        (∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc)) ∧
        IsTurtleNeck S (u 2) (v 2) K Z ∧ IsGraphPathWithEnds S.G K (u 2) (v 2) ∧
        Disjoint V(P 0) V(P 1) ∧ (∀ i, Disjoint V(P i) V(K)) ∧
        (∀ i, a i ∈ S.Ω.interval (u 2) (v 2) \ Z) ∧
        (∀ i, b i ∈ closedSocietyInterval S.Ω (v 2) (u 2) \ {u 2, v 2}) ∧
        (∀ i j, b i ∉ V(P j)) ∧
        ¬ ({b 0, b 1} : Set V) ⊆ V(P 0) ∪ closedSocietyInterval S.Ω (v 2) (u 0) ∧
        ¬ ({b 0, b 1} : Set V) ⊆ V(P 1) ∪ closedSocietyInterval S.Ω (v 1) (u 2) ∧
        (∀ i, IsGraphPathWithEnds S.G (Q i) (a i) (b i)) ∧ Disjoint V(Q 0) V(Q 1) ∧
        (∀ i, Disjoint (V(Q i) \ {a i, b i}) (V(P 0) ∪ V(P 1) ∪ V(K) ∪ S.Ω.bar))) →
      IsMinor (clique 6) G := by
  obtain ⟨L₁, hL₁, hone⟩ := one_leg_matching_minor
  obtain ⟨L₂, _, hthree⟩ := three_crossed_paths_minor_of_deep_nest
  obtain ⟨L₃, hcomb⟩ := perpendicular_crossed_matching_of_deep_nest 5
  refine ⟨max L₁ (max L₂ L₃), hL₁.trans (le_max_left _ _), ?_⟩
  intro V _ G S S₀ N s hs hSG hcomp hn
    ⟨u, v, P, Q, K, Z, a, b, hcw, hP, hneck, hK, hPd, hPK, ha, hb, hboff, hbl, hbr, hQ, hQd, hQi⟩
  have hnear (i : Fin 2) : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, a i, v 2] :=
    insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1]) (R := []) hcw (ha i).1
  have hb' (i : Fin 2) : b i ∈ S.Ω.interval (v 2) (u 2) := by
    rcases (hb i).1 with (h | h) | h
    · exact ((hb i).2 (Or.inr h)).elim
    · exact ((hb i).2 (Or.inl h)).elim
    · exact h
  have hQd' {i j : Fin 2} (hij : i ≠ j) : Disjoint V(Q i) V(Q j) := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact hQd | exact hQd.symm
  have htop (i j : Fin 2) : a i ∉ V(P j) := by
    intro h
    rcases (hP j).2 ⟨h, (ha i).1.1.1⟩ with he | he
    · have hl : ([u j.castSucc, a i] : List V).Sublist [u 0, u 1, v 0, v 1, u 2, a i, v 2] := by
        fin_cases j <;>
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
      exact (show u j.castSucc ≠ a i from by simpa using ((hnear i).sublist hl).1) he.symm
    · have hl : ([v j.castSucc, a i] : List V).Sublist [u 0, u 1, v 0, v 1, u 2, a i, v 2] := by
        fin_cases j <;>
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
      exact (show v j.castSucc ≠ a i from by simpa using ((hnear i).sublist hl).1) he.symm
  have hQP (i j : Fin 2) : Disjoint V(Q i) V(P j) := by
    refine Set.disjoint_left.mpr (fun x hx hxp => ?_)
    have hlegs : x ∈ V(P 0) ∪ V(P 1) := by
      fin_cases j
      · exact Or.inl hxp
      · exact Or.inr hxp
    refine Set.disjoint_left.mp (hQi i) ⟨hx, ?_⟩ (Or.inl (Or.inl hlegs))
    rintro (rfl | rfl)
    · exact htop i j hxp
    · exact hboff i j hxp
  have hQK (i : Fin 2) : Disjoint V(Q i) V(K) := by
    refine Set.disjoint_left.mpr (fun x hx hxK =>
      Set.disjoint_left.mp (hQi i) ⟨hx, ?_⟩ (Or.inl (Or.inr hxK)))
    rintro (rfl | rfl)
    · rcases (turtle_neck_boundary hneck ⟨hxK, (ha i).1.1.1⟩).2 with h | h | h
      · exact (ha i).1.1.2 (Or.inl h)
      · exact (ha i).1.1.2 (Or.inr h)
      · exact (ha i).2 h
    · rcases (turtle_neck_boundary hneck ⟨hxK, (hb' i).1.1⟩).1 with (h | h) | h
      · exact (hb i).2 (Or.inl h)
      · exact (hb i).2 (Or.inr h)
      · exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap (v 2) (u 2)) (hb' i) h
  have hB (i : Fin 2) : S.IsOmegaPathWithEnds (Q i) (b i) (a i) :=
    ⟨(hQ i).symm, fun he => Set.disjoint_left.mp (S.Ω.disjoint_interval_swap (v 2) (u 2))
      (hb' i) (he.symm ▸ (ha i).1), (hb' i).1.1, (ha i).1.1.1⟩
  have hK' : S.IsOmegaPathWithEnds K (u 2) (v 2) :=
    ⟨hK, by
      have hl : ([u 2, v 2] : List V).Sublist [u 0, u 1, v 0, v 1, u 2, v 2] := by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
      simpa using (hcw.sublist hl).1,
      hcw.2.1 _ (by simp), hcw.2.1 _ (by simp)⟩
  have hbn (i j : Fin 2) : b i ≠ u j.castSucc ∧ b i ≠ v j.castSucc :=
    ⟨fun he => hboff i j (he.symm ▸ (hP j).1.1.left_mem),
      fun he => hboff i j (he.symm ▸ (hP j).1.1.right_mem)⟩
  have hcentral {i j k : Fin 2} (hij : i ≠ j)
      (hc : S.Ω.IsClockwiseSeq [u k.castSucc, b i, v k.castSucc, u 2, v 2]) :
      IsMinor (clique 6) G :=
    hone ((le_max_left _ _).trans hs) hSG hcomp hn hc (ha i).1 (ha j).1 (hb' j)
      (hbn j k).1 (fun he => Set.disjoint_left.mp (hQd' hij)
        (hQ i).right_mem (he ▸ (hQ j).right_mem))
      (hbn j k).2 (hP k).1 (hB i) hK' (hB j)
      (hQP i k).symm (hPK k) (hQP j k).symm (hQK i) (hQd' hij) (hQK j).symm
  have extreme {i j : Fin 2} (hij : i ≠ j)
      (hi : b i ∈ S.Ω.interval (v 2) (u 0)) (hj : b j ∈ S.Ω.interval (v 1) (u 2)) :
      IsMinor (clique 6) G := by
    have hneq : a i ≠ a j := fun he =>
      Set.disjoint_left.mp (hQd' hij) (hQ i).left_mem (he ▸ (hQ j).left_mem)
    have hpos := (ha j).1
    rw [S.Ω.interval_eq_union_of_mem (ha i).1] at hpos
    rcases hpos with (hbefore | hsame) | hafter
    · have hnear' : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, a j, a i, v 2] :=
        insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1]) (R := [v 2]) (hnear i) hbefore
      have hright : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, b j, u 2, a j, a i, v 2] :=
        insert_in_clockwise_gap (L := [u 0, u 1, v 0]) (R := [a j, a i, v 2]) hnear' hj
      have hrot : S.Ω.IsClockwiseSeq [v 2, u 0, u 1, v 0, v 1, b j, u 2, a j, a i] :=
        (show S.Ω.IsClockwiseSeq ([u 0, u 1, v 0, v 1, b j, u 2, a j, a i] ++ [v 2]) from hright).append_comm
      have hall : S.Ω.IsClockwiseSeq [v 2, b i, u 0, u 1, v 0, v 1, b j, u 2, a j, a i] :=
        insert_in_clockwise_gap (L := []) (R := [u 1, v 0, v 1, b j, u 2, a j, a i]) hrot hi
      let t : Fin 10 → V := ![b i, u 0, u 1, v 0, v 1, b j, u 2, a j, a i, v 2]
      let F : Fin 5 → Graph V (Sym2 V) := ![P 0, P 1, K, Q i, Q j]
      let x := t ∘ boundaryTurtleLabels ∘ Sum.inl
      let y := t ∘ boundaryTurtleLabels ∘ Sum.inr
      have hcw' : N.Ω.IsClockwiseSeq (List.ofFn t) := by
        rw [hcomp.2.1]
        have ho := (show S.Ω.IsClockwiseSeq ([v 2] ++
          [b i, u 0, u 1, v 0, v 1, b j, u 2, a j, a i]) from hall).append_comm
        convert ho using 1
        simp only [List.ofFn_succ, List.ofFn_zero]
        rfl
      have hF (k : Fin 5) : S.IsOmegaPathWithEnds (F k) (x k) (y k) := by
        fin_cases k
        · exact (hP 0).1
        · exact (hP 1).1
        · exact hK'
        · exact (hB i).symm S
        · exact (hB j).symm S
      have hc01 : S.Ω.Crosses (u 0) (v 0) (u 1) (v 1) := Or.inl (hcw.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
      have hc23 : S.Ω.Crosses (u 2) (v 2) (a i) (b i) := by
        have h : S.Ω.Crosses (v 2) (u 2) (b i) (a i) := Or.inl (hall.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
        exact h.swap_left.swap_right
      have hc24 : S.Ω.Crosses (u 2) (v 2) (a j) (b j) := by
        have h : S.Ω.Crosses (v 2) (u 2) (b j) (a j) := Or.inl (hall.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
        exact h.swap_left.swap_right
      have hcross (k : Fin 5) : ∃ l ≠ k, N.Ω.Crosses (x l) (y l) (x k) (y k) := by
        rw [hcomp.2.1]
        fin_cases k
        · exact ⟨1, by decide, hc01.symm⟩
        · exact ⟨0, by decide, hc01⟩
        · exact ⟨3, by decide, hc23.symm⟩
        · exact ⟨2, by decide, hc23⟩
        · exact ⟨2, by decide, hc24⟩
      have hdis : Pairwise fun k l => Disjoint V(F k) V(F l) := by
        intro k l hkl
        fin_cases k <;> fin_cases l <;>
          first | exact (hkl rfl).elim | exact hPd | exact hPd.symm | exact hPK _ | exact (hPK _).symm |
            exact hQP _ _ | exact (hQP _ _).symm | exact hQK _ | exact (hQK _).symm |
            exact hQd' hij | exact hQd' hij.symm
      have hM := hcomb x y ((le_max_right _ _).trans ((le_max_right _ _).trans hs)) hSG hcomp hn
        (fun k => hcomp.2.1.symm ▸ (hF k).2.2.1) (fun k => hcomp.2.1.symm ▸ (hF k).2.2.2)
        (fun k => (hF k).2.1) hcross ⟨F, fun k => (hF k).1, hdis⟩
      exact minor_of_clockwise_ten_rail_matching_cap hSG hcomp.1.1.2.1 t boundaryTurtleLabels hcw' hM
        single_neck_turtle_boundary_ends_certificate
    · exact (hneq hsame.symm).elim
    · have hnear' : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, a i, a j, v 2] :=
        insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1, u 2]) (R := []) (hnear i) hafter
      have hright : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, b j, u 2, a i, a j, v 2] :=
        insert_in_clockwise_gap (L := [u 0, u 1, v 0]) (R := [a i, a j, v 2]) hnear' hj
      have hrot : S.Ω.IsClockwiseSeq [v 2, u 0, u 1, v 0, v 1, b j, u 2, a i, a j] :=
        (show S.Ω.IsClockwiseSeq ([u 0, u 1, v 0, v 1, b j, u 2, a i, a j] ++ [v 2]) from hright).append_comm
      have hall : S.Ω.IsClockwiseSeq [b i, u 0, u 1, v 0, v 1, b j, u 2, a i, a j, v 2] := by
        have ho : S.Ω.IsClockwiseSeq [v 2, b i, u 0, u 1, v 0, v 1, b j, u 2, a i, a j] :=
          insert_in_clockwise_gap (L := []) (R := [u 1, v 0, v 1, b j, u 2, a i, a j]) hrot hi
        exact (show S.Ω.IsClockwiseSeq ([v 2] ++
          [b i, u 0, u 1, v 0, v 1, b j, u 2, a i, a j]) from ho).append_comm
      let x : Fin 3 → V := ![b i, b j, u 2]
      let y : Fin 3 → V := ![a i, a j, v 2]
      let F : Fin 3 → Graph V (Sym2 V) := ![Q i, Q j, K]
      have hF (k : Fin 3) : S.IsOmegaPathWithEnds (F k) (x k) (y k) := by
        fin_cases k
        · exact hB i
        · exact hB j
        · exact hK'
      have hc : S.Ω.IsClockwiseSeq [x 0, x 1, x 2, y 0, y 1, y 2] := hall.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
      refine hthree x y ((le_max_left _ _).trans ((le_max_right _ _).trans hs)) hSG hcomp hn
        (fun k => hcomp.2.1.symm ▸ (hF k).2.2.1) (fun k => hcomp.2.1.symm ▸ (hF k).2.2.2)
        (fun k => (hF k).2.1) (hcomp.2.1.symm ▸ three_crossings_of_clockwise hc)
        ⟨F, fun k => (hF k).1, ?_⟩
      intro k l hkl
      fin_cases k <;> fin_cases l <;>
        first | exact (hkl rfl).elim | exact hQd' hij | exact hQd' hij.symm | exact hQK _ |
          exact (hQK _).symm
  rcases turtle_boundary_end_slot hcw (hb' 0) (hbn 0) with h₀ | ⟨k, hc⟩ | h₀
  · rcases turtle_boundary_end_slot hcw (hb' 1) (hbn 1) with h₁ | ⟨k, hc⟩ | h₁
    · apply (hbl ?_).elim
      rintro z (rfl | rfl)
      · exact Or.inr (Or.inr h₀)
      · exact Or.inr (Or.inr h₁)
    · exact hcentral (i := 1) (j := 0) (by decide) hc
    · exact extreme (i := 0) (j := 1) (by decide) h₀ h₁
  · exact hcentral (i := 0) (j := 1) (by decide) hc
  · rcases turtle_boundary_end_slot hcw (hb' 1) (hbn 1) with h₁ | ⟨k, hc⟩ | h₁
    · exact extreme (i := 1) (j := 0) (by decide) h₁ h₀
    · exact hcentral (i := 1) (j := 0) (by decide) hc
    · apply (hbr ?_).elim
      rintro z (rfl | rfl)
      · exact Or.inr (Or.inr h₀)
      · exact Or.inr (Or.inr h₁)


/-- All turtles with vertex-disjoint bodies and a path through the neck
force a minor in a sufficiently deep nest. The two body attachments may
lie on different legs, on one leg and the far boundary, or on the far
boundary alone. -/
theorem turtle_disjoint_bodies_neck_path_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      (∃ (u v : Fin 3 → V) (P Q : Fin 2 → Graph V (Sym2 V)) (K : Graph V (Sym2 V))
        (Z : Set V) (a b : Fin 2 → V),
        S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2] ∧
        (∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc)) ∧
        IsTurtleNeck S (u 2) (v 2) K Z ∧ IsGraphPathWithEnds S.G K (u 2) (v 2) ∧
        Disjoint V(P 0) V(P 1) ∧ (∀ i, Disjoint V(P i) V(K)) ∧
        (∀ j, b j ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2}) ∧
        ¬ ({b 0, b 1} : Set V) ⊆ V(P 0) ∪ closedSocietyInterval S.Ω (v 2) (u 0) ∧
        ¬ ({b 0, b 1} : Set V) ⊆ V(P 1) ∪ closedSocietyInterval S.Ω (v 1) (u 2) ∧
        (∀ i, a i ∈ S.Ω.interval (u 2) (v 2) \ Z ∧ IsGraphPathWithEnds S.G (Q i) (a i) (b i) ∧
          Disjoint (V(Q i) \ {a i, b i}) (V(P 0) ∪ V(P 1) ∪ V(K) ∪ S.Ω.bar)) ∧
        Disjoint V(Q 0) V(Q 1)) →
      IsMinor (clique 6) G := by
  classical
  obtain ⟨L₂, hL₂, htwo⟩ := turtle_different_legs_minor_of_deep_nest
  obtain ⟨L₁, _, hone⟩ := turtle_one_leg_one_boundary_minor_of_deep_nest
  obtain ⟨L₀, _, hnone⟩ := turtle_boundary_ends_minor_of_deep_nest
  refine ⟨max L₂ (max L₁ L₀), hL₂.trans (le_max_left _ _), ?_⟩
  intro V _ G S S₀ N s hs hSG hcomp hn
    ⟨u, v, P, Q, K, Z, a, b, hcw, hP, hneck, hK, hPd, hPK, hb, hbl, hbr, hQ, hQd⟩
  have hQd' {i j : Fin 2} (hne : i ≠ j) : Disjoint V(Q i) V(Q j) := by
    fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim | exact hQd | exact hQd.symm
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
  have hfar {i : Fin 2} (hoff : ¬ ∃ j, b i ∈ V(P j)) :
      b i ∈ closedSocietyInterval S.Ω (v 2) (u 2) \ {u 2, v 2} := by
    refine ⟨?_, (hb i).2⟩
    rcases (hb i).1 with (h | h) | h
    · exact (hoff ⟨0, h⟩).elim
    · exact (hoff ⟨1, h⟩).elim
    · exact h
  have hcase₂ {i j : Fin 2} (hne : i ≠ j) (hi : b i ∈ V(P 0)) (hj : b j ∈ V(P 1)) :
      IsMinor (clique 6) G := by
    let ix : Fin 2 → Fin 2 := ![i, j]
    have hattach (k : Fin 2) : b (ix k) ∈ V(P k) := by
      fin_cases k
      · exact hi
      · exact hj
    have hint (k : Fin 2) :
        Disjoint (V(Q (ix k)) \ {a (ix k), b (ix k)}) ((⋃ j, V(P j)) ∪ V(K)) := by
      apply (hQ (ix k)).2.2.mono_right
      rintro z (hz | hz)
      · obtain ⟨j, hz⟩ := mem_iUnion.mp hz
        fin_cases j
        · exact Or.inl (Or.inl (Or.inl hz))
        · exact Or.inl (Or.inl (Or.inr hz))
      · exact Or.inl (Or.inr hz)
    exact htwo ((le_max_left _ _).trans hs) hSG hcomp hn ⟨u, v, a ∘ ix, b ∘ ix, P, Q ∘ ix,
      K, Z, hcw, hP, hneck, hK, hPd, hPK, fun k => (hQ (ix k)).1, hattach,
      fun k => (hQ (ix k)).2.1, hQd' hne, hint⟩
  have hcase₁ {i j : Fin 2} (hne : i ≠ j) (hi : ∃ k, b i ∈ V(P k))
      (hj : ¬ ∃ k, b j ∈ V(P k)) : IsMinor (clique 6) G :=
    hone ((le_max_left _ _).trans ((le_max_right _ _).trans hs)) hSG hcomp hn
      ⟨u, v, P, K, Q i, Q j, Z, a i, a j, b i, b j, hcw, hP, hneck, hK, hPd, hPK,
        (hQ i).1, (hQ j).1, hi, fun k h => hj ⟨k, h⟩, hfar hj,
        (hQ i).2.1, (hQ j).2.1, hQd' hne, (hQ i).2.2, (hQ j).2.2⟩
  by_cases h₀ : ∃ i, b 0 ∈ V(P i)
  · by_cases h₁ : ∃ i, b 1 ∈ V(P i)
    · obtain ⟨i, hi⟩ := h₀
      obtain ⟨j, hj⟩ := h₁
      fin_cases i <;> fin_cases j
      · exact (hno_same 0 hi hj).elim
      · exact hcase₂ (i := 0) (j := 1) (by decide) hi hj
      · exact hcase₂ (i := 1) (j := 0) (by decide) hj hi
      · exact (hno_same 1 hi hj).elim
    · exact hcase₁ (i := 0) (j := 1) (by decide) h₀ h₁
  · by_cases h₁ : ∃ i, b 1 ∈ V(P i)
    · exact hcase₁ (i := 1) (j := 0) (by decide) h₁ h₀
    · have hoff (i j : Fin 2) : b i ∉ V(P j) := by
        intro h
        fin_cases i
        · exact h₀ ⟨j, h⟩
        · exact h₁ ⟨j, h⟩
      exact hnone ((le_max_right _ _).trans ((le_max_right _ _).trans hs)) hSG hcomp hn
        ⟨u, v, P, Q, K, Z, a, b, hcw, hP, hneck, hK, hPd, hPK, fun i => (hQ i).1,
          fun i => hfar (fun ⟨j, h⟩ => hoff i j h), hoff, hbl, hbr,
          fun i => (hQ i).2.1, hQd, fun i => (hQ i).2.2⟩

/-- A single body ending strictly between two consecutive leg toes gives
three crossed paths or a gridlet with the two legs and the path neck.
The other body may intersect this body. -/
theorem turtle_middle_attachment_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S T : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ}
      {u v : Fin 3 → V} {P : Fin 2 → Graph V (Sym2 V)} {K Q : Graph V (Sym2 V)} {a b : V},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition T N → N.HasBreadthGe s →
      S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2] →
      (∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc)) →
      IsGraphPathWithEnds S.G K (u 2) (v 2) → IsGraphPathWithEnds S.G Q a b →
      Disjoint V(P 0) V(P 1) → (∀ i, Disjoint V(P i) V(K)) →
      (∀ i, Disjoint V(P i) V(Q)) → Disjoint V(K) V(Q) →
      a ∈ S.Ω.interval (u 2) (v 2) →
      (b ∈ S.Ω.interval (u 0) (u 1) ∨ b ∈ S.Ω.interval (u 1) (v 0) ∨
        b ∈ S.Ω.interval (v 0) (v 1)) → IsMinor (clique 6) G := by
  obtain ⟨L₃, hL₃, hthree⟩ := three_crossed_paths_minor_of_deep_nest
  obtain ⟨L₄, _, hgrid⟩ := gridlet_minor_of_deep_nest
  refine ⟨max L₃ L₄, hL₃.trans (le_max_left _ _), ?_⟩
  intro V _ G S T N s u v P K Q a b hs hSG comp hn hc hP hK hQ hd hPK hPQ hKQ ha hb
  have hcw : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, a, v 2] :=
    insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1]) (R := []) hc ha
  have path {x y : V} {R : Graph V (Sym2 V)} (hp : IsGraphPathWithEnds S.G R x y)
      (hxy : S.Ω.IsClockwiseSeq [x, y]) : S.IsOmegaPathWithEnds R x y :=
    ⟨hp, by simpa using hxy.1, hxy.2.1 _ (by simp), hxy.2.1 _ (by simp)⟩
  have grid (x y : Fin 4 → V) (F : Fin 4 → Graph V (Sym2 V))
      (hc : S.Ω.IsClockwiseSeq [x 0, x 1, x 2, y 1, x 3, y 0, y 3, y 2])
      (hp : ∀ i, IsGraphPathWithEnds S.G (F i) (x i) (y i))
      (hd : Pairwise fun i j => Disjoint V(F i) V(F j)) : IsMinor (clique 6) G := by
    refine hgrid x y F ((le_max_right _ _).trans hs) hSG comp hn (Or.inl hc) ?_
      (fun i j hij w hw => (Set.disjoint_left.mp (hd hij) hw.1 hw.2).elim)
    intro i
    apply path (hp i)
    fin_cases i
    · exact hc.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    · exact hc.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    · exact hc.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    · exact hc.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  rcases hb with hb | hb | hb
  · have hleft : S.Ω.IsClockwiseSeq [u 0, b, u 1, v 0, v 1, u 2, a, v 2] :=
      insert_in_clockwise_gap (L := []) (R := [v 0, v 1, u 2, a, v 2]) hcw hb
    have horder : S.Ω.IsClockwiseSeq [b, u 1, v 0, v 1, u 2, a, v 2, u 0] :=
      (show S.Ω.IsClockwiseSeq ([u 0] ++ [b, u 1, v 0, v 1, u 2, a, v 2]) from hleft).append_comm
    refine grid ![b, u 1, v 0, u 2] ![a, v 1, u 0, v 2] ![Q, P 1, P 0, K] horder ?_ ?_
    · intro i
      fin_cases i
      · exact hQ.symm
      · exact (hP 1).1.1
      · exact (hP 0).1.1.symm
      · exact hK
    · intro i j h
      fin_cases i <;> fin_cases j <;>
        first | exact (h rfl).elim | exact hd | exact hd.symm | exact hPK _ | exact (hPK _).symm |
          exact hPQ _ | exact (hPQ _).symm | exact hKQ | exact hKQ.symm
  · have hmid : S.Ω.IsClockwiseSeq [u 0, u 1, b, v 0, v 1, u 2, a, v 2] :=
      insert_in_clockwise_gap (L := [u 0]) (R := [v 1, u 2, a, v 2]) hcw hb
    let x : Fin 3 → V := ![u 0, u 1, b]
    let y : Fin 3 → V := ![v 0, v 1, a]
    let F : Fin 3 → Graph V (Sym2 V) := ![P 0, P 1, Q]
    have hc : S.Ω.IsClockwiseSeq [x 0, x 1, x 2, y 0, y 1, y 2] := hmid.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    exact hthree x y ((le_max_left _ _).trans hs) hSG comp hn
      (fun i => comp.2.1.symm ▸ hc.2.1 _ (by fin_cases i <;> simp [x]))
      (fun i => comp.2.1.symm ▸ hc.2.1 _ (by fin_cases i <;> simp [y]))
      (fun i => by
        have hsub : ([x i, y i] : List V).Sublist [x 0, x 1, x 2, y 0, y 1, y 2] := by
          fin_cases i <;>
            repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
        simpa using (hc.sublist hsub).1)
      (comp.2.1.symm ▸ three_crossings_of_clockwise hc)
      ⟨F, by
        intro i
        fin_cases i
        · exact (hP 0).1.1
        · exact (hP 1).1.1
        · exact hQ.symm,
        by
          intro i j h
          fin_cases i <;> fin_cases j <;>
            first | exact (h rfl).elim | exact hd | exact hd.symm | exact hPQ _ | exact (hPQ _).symm⟩
  · have hright : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, b, v 1, u 2, a, v 2] :=
      insert_in_clockwise_gap (L := [u 0, u 1]) (R := [u 2, a, v 2]) hcw hb
    have horder : S.Ω.IsClockwiseSeq [v 1, u 2, a, v 2, u 0, u 1, v 0, b] :=
      (show S.Ω.IsClockwiseSeq ([u 0, u 1, v 0, b] ++ [v 1, u 2, a, v 2]) from hright).append_comm
    refine grid ![v 1, u 2, a, u 0] ![u 1, v 2, b, v 0] ![P 1, K, Q, P 0] horder ?_ ?_
    · intro i
      fin_cases i
      · exact (hP 1).1.1.symm
      · exact hK
      · exact hQ
      · exact (hP 0).1.1
    · intro i j h
      fin_cases i <;> fin_cases j <;>
        first | exact (h rfl).elim | exact hd | exact hd.symm | exact hPK _ | exact (hPK _).symm |
          exact hPQ _ | exact (hPQ _).symm | exact hKQ | exact hKQ.symm

end Paper2.ExtLinkages
