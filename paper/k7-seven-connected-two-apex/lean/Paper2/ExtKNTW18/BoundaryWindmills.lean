module

public import Paper2.ExtKNTW18.Windmills
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section7
import GraphMinor.GM14.AnnulusRural

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor GraphMinor.GM09

variable {V E : Type} {S : Society V E}

local macro "subsequence" : tactic =>
  `(tactic| repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons |
    exact List.Sublist.slnil)

private theorem clockwise_interval {Ω : CyclicPerm V} {a b c : V}
    (h : Ω.IsClockwise3 a b c) : b ∈ Ω.interval a c := by
  obtain ⟨hab, _, hbc, _, hb, _⟩ := Ω.isClockwise3_iff.mp h
  exact ⟨⟨hb, fun he => he.elim hab.symm hbc⟩, h⟩

private theorem outside_closed_interval {Ω : CyclicPerm V} {a b c : V}
    (h : b ∈ Ω.interval c a) : b ∉ closedSocietyInterval Ω a c := by
  rintro (hb | hb)
  · exact h.1.2 ((pair_comm a c) ▸ hb)
  · exact Set.disjoint_left.mp (Ω.disjoint_interval_swap _ _) h hb

private theorem clockwise_reverse {Ω : CyclicPerm V} {L : List V}
    (h : Ω.IsClockwiseSeq L) : Ω⁻¹.IsClockwiseSeq L.reverse := by
  refine ⟨List.nodup_reverse.mpr h.1, fun w hw => h.2.1 w (List.mem_reverse.mp hw), ?_⟩
  intro i hi
  have hin : i < L.length := by simpa using hi
  let j := L.length - 1 - i
  let k := L.length - 1 - (i + 1) % L.length
  have hj : j < L.length := by dsimp [j]; omega
  have hk : k < L.length := by
    have := Nat.mod_lt (i + 1) (by omega : 0 < L.length)
    dsimp [k]
    omega
  have he : (k + 1) % L.length = j := by
    by_cases hnext : i + 1 < L.length
    · simp only [k, j, Nat.mod_eq_of_lt hnext]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hi' : i + 1 = L.length := by omega
      rw [show j = 0 by dsimp [j]; omega, show k + 1 = L.length by simp [k, hi']; omega,
        Nat.mod_self]
  have hhit := h.2.2 k hk
  have hnext : Ω.FirstHitIn {v | v ∈ L} L[k] L[j] := by simpa only [he] using hhit
  have hrev := GM14.firstHitIn_reverse_of_firstHitIn
    (h.2.1 _ (List.getElem_mem hk)) (List.getElem_mem hk) hnext
  simpa only [List.length_reverse, List.getElem_reverse, List.mem_reverse, j, k] using hrev

private theorem bump_symm {P : Graph V E} {a b : V} (h : IsBump S P a b) :
    IsBump S P b a :=
  ⟨Society.IsOmegaPathWithEnds.symm S h.1, h.2.trans (pair_comm _ _).subset⟩

private theorem bump_internal_avoids_boundary {P : Graph V E} {a b : V}
    (h : IsBump S P a b) : Disjoint (V(P) \ {a, b}) S.Ω.bar :=
  Set.disjoint_left.mpr fun _ hp hb => hp.2 (h.2 ⟨hp.1, hb⟩)

/-- A two-path neck with the two body attachments on opposite sides of
its excluded interval. The first destination misses the first leg's side,
and the second destination misses the second leg's side. -/
private theorem turtle_of_split_neck {A B C D R T : Graph V E}
    {a b c d u v p q r t s w : V}
    (horder : S.Ω.IsClockwiseSeq [a, b, c, d, u, v])
    (hneck : S.Ω.IsClockwiseSeq [u, p, q, v])
    (hr : r ∈ S.Ω.interval u p) (ht : t ∈ S.Ω.interval q v)
    (hs : s ∈ S.Ω.interval v u) (hw : w ∈ S.Ω.interval v u) (hsw : s ≠ w)
    (hA : IsBump S A a c) (hB : IsBump S B b d)
    (hC : IsBump S C u p) (hD : IsBump S D v q)
    (hAB : Disjoint V(A) V(B)) (hAC : Disjoint V(A) V(C)) (hAD : Disjoint V(A) V(D))
    (hBC : Disjoint V(B) V(C)) (hBD : Disjoint V(B) V(D)) (hCD : Disjoint V(C) V(D))
    (hleft : ∃ e ∈ ({s, w} : Set V), e ∉ V(A) ∧ e ∈ S.Ω.interval a v)
    (hright : ∃ e ∈ ({s, w} : Set V), e ∉ V(B) ∧ e ∈ S.Ω.interval u d)
    (hR : IsGraphPathWithEnds S.G R r s) (hT : IsGraphPathWithEnds S.G T t w)
    (hRdis : Disjoint (V(R) \ {r, s}) (V(A) ∪ V(B) ∪ (V(C) ∪ V(D)) ∪ S.Ω.bar))
    (hTdis : Disjoint (V(T) \ {t, w}) (V(A) ∪ V(B) ∪ (V(C) ∪ V(D)) ∪ S.Ω.bar)) :
    HasTurtle S := by
  classical
  let L := subgraphUnion S.G C D
  let Z := closedSocietyInterval S.Ω p q
  have hL : V(L) = V(C) ∪ V(D) := vertexSet_subgraphUnion S.G _ _
  have hpuv : p ∈ S.Ω.interval u v := clockwise_interval (hneck.sublist (by subsequence))
  have hquv : q ∈ S.Ω.interval u v := clockwise_interval (hneck.sublist (by subsequence))
  have hpq : p ≠ q := (S.Ω.isClockwise3_iff.mp
    (show S.Ω.IsClockwise3 u p q from hneck.sublist (by subsequence))).2.2.1
  have hZ : IsTurtleNeck S u v L Z := by
    right
    refine ⟨p, q, C, D, Or.inr hpuv, Or.inr hquv, hC, hD,
      hCD.inter_eq.subset.trans (empty_subset _), rfl, ?_⟩
    have hpq' : S.Ω.IsClockwise3 u p q := hneck.sublist (by subsequence)
    change Z = (if p = q then {p} else if _ then _ else _)
    rw [ite_eq_right hpq, ite_eq_left (Or.inl hpq')]
  have hmR : r ∈ S.Ω.interval u v \ Z := by
    refine ⟨S.Ω.interval_subset_interval_left hpuv hr, ?_⟩
    apply outside_closed_interval
    exact S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_right_of_mem_interval_left
      (clockwise_interval (hneck.sublist (by subsequence)) : p ∈ S.Ω.interval u q) hr)
  have hmT : t ∈ S.Ω.interval u v \ Z := by
    refine ⟨S.Ω.interval_subset_interval_right hquv ht, ?_⟩
    apply outside_closed_interval
    exact S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_left_of_mem_interval_right
      (clockwise_interval (hneck.sublist (by subsequence)) : q ∈ S.Ω.interval p v) ht)
  refine ⟨![a, b, u], ![c, d, v], ![A, B], L, Z, ![r, t], ![s, w], ![R, T],
    horder, hA, hB, hZ, hAB, hL ▸ disjoint_union_right.mpr ⟨hAC, hAD⟩,
    hL ▸ disjoint_union_right.mpr ⟨hBC, hBD⟩, hsw, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨Or.inr (Or.inr hs), fun he => hs.1.2 ((pair_comm u v) ▸ he)⟩
    · exact ⟨Or.inr (Or.inr hw), fun he => hw.1.2 ((pair_comm u v) ▸ he)⟩
  · intro he
    obtain ⟨e, he', heA, heSide⟩ := hleft
    exact (he he').elim heA (outside_closed_interval heSide)
  · intro he
    obtain ⟨e, he', heB, heSide⟩ := hright
    exact (he he').elim heB (outside_closed_interval heSide)
  · intro i
    rw [hL]
    fin_cases i
    · exact ⟨hmR, hR, hRdis⟩
    · exact ⟨hmT, hT, hTdis⟩

private theorem doublecross_of_boundary_spokes {Ω : CyclicPerm V}
    (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    {A B P Q R : Graph V E} {a b c d x u z v w : V}
    (h : Ω.IsClockwiseSeq [a, b, c, d, x, u, z, v, w])
    (hA : IsBump S A a c) (hB : IsBump S B b d)
    (hP : IsBump S P u v) (hQ : IsBump S Q x z)
    (hR : IsGraphPathWithEnds S.G R w x)
    (hAB : Disjoint V(A) V(B)) (hPQ : Disjoint V(P) V(Q))
    (hc : Disjoint (V(A) ∪ V(B)) (V(P) ∪ V(Q)))
    (hRA : Disjoint (V(R) \ {w, x}) (V(A) ∪ V(B)))
    (hRP : Disjoint (V(R) \ {w, x}) (V(P) ∪ V(Q))) :
    HasSeparatedDoublecross S := by
  let F : Fin 4 → Graph V E := ![A, B, Q, P]
  have hwb : w ∈ Ω.interval v b := by
    apply clockwise_interval
    have hc' : Ω.IsClockwiseSeq ([a, b, c, d, x, u, z] ++ [v, w]) := h
    exact hc'.append_comm.sublist (by subsequence)
  have hx : x ∈ Ω.interval d z := clockwise_interval (h.sublist (by subsequence))
  have hxu : x ≠ u := (Ω.isClockwise3_iff.mp
    (show Ω.IsClockwise3 d x u from h.sublist (by subsequence))).2.2.1
  have hwc : w ≠ c := (Ω.isClockwise3_iff.mp
    (show Ω.IsClockwise3 c v w from h.sublist (by subsequence))).2.1.symm
  refine ⟨Ω, ![a, b, x, u], ![c, d, z, v], F, R, w, x, hΩ,
    h.sublist (by subsequence), ?_, ?_, hR,
    ⟨Or.inr (Or.inr hwb), ?_⟩, ⟨Or.inl hQ.1.1.left_mem, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hQ
    · exact hP
  · have hAQ := hc.mono subset_union_left subset_union_right
    have hAP := hc.mono subset_union_left subset_union_left
    have hBQ := hc.mono subset_union_right subset_union_right
    have hBP := hc.mono subset_union_right subset_union_left
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | assumption
      | exact hAB.symm
      | exact hPQ.symm
      | exact hAQ.symm
      | exact hAP.symm
      | exact hBQ.symm
      | exact hBP.symm
  · rintro (he | he | he)
    · exact hwb.1.2 (Or.inr he)
    · exact hwc he
    · exact hwb.1.2 (Or.inl he)
  · rintro (he | he | he)
    · exact hx.1.2 (Or.inl he)
    · exact hx.1.2 (Or.inr he)
    · exact hxu he
  · apply Set.disjoint_left.mpr
    intro y hy hF
    obtain ⟨i, hi⟩ := mem_iUnion.mp hF
    fin_cases i
    · exact Set.disjoint_left.mp hRA hy (Or.inl hi)
    · exact Set.disjoint_left.mp hRA hy (Or.inr hi)
    · exact Set.disjoint_left.mp hRP hy (Or.inr hi)
    · exact Set.disjoint_left.mp hRP hy (Or.inl hi)

/-- Two vanes of a boundary-hub windmill and an exterior disjoint cross
give an obstruction once the hub lies outside the two-vane block. -/
theorem obstruction_of_boundary_windmill_with_clean_cross {m : ℕ} {x : V}
    {u z v : Fin m → V} {P Q : Fin m → Graph V E} (h : IsWindmill S x u z v P Q)
    {i j : Fin m} (hij : i ≠ j)
    {A B : Graph V E} {a b c d : V}
    (hA : IsBump S A a c) (hB : IsBump S B b d) (hAB : Disjoint V(A) V(B))
    (hi : Disjoint (V(A) ∪ V(B)) (V(P i) ∪ V(Q i)))
    (hj : Disjoint (V(A) ∪ V(B)) (V(P j) ∪ V(Q j)))
    (horder :
      S.Ω.IsClockwiseSeq [a, b, c, d, x, u i, z i, v i, u j, z j, v j] ∨
      S.Ω.IsClockwiseSeq [u i, z i, v i, u j, z j, v j, x, a, b, c, d] ∨
      S.Ω.IsClockwiseSeq [u i, z i, v i, u j, z j, v j, a, x, b, c, d] ∨
      S.Ω.IsClockwiseSeq [u i, z i, v i, u j, z j, v j, a, b, x, c, d] ∨
      S.Ω.IsClockwiseSeq [u i, z i, v i, u j, z j, v j, a, b, c, x, d]) :
    HasSocietyObstruction S := by
  have hx : x ∈ S.Ω.bar := by
    rcases horder with h | h | h | h | h <;> exact h.2.1 _ (by simp)
  have hP (k : Fin m) := (h.2.2.1 k).1
  have hQ (k : Fin m) : IsBump S (Q k) x (z k) := by
    have hz : z k ∈ S.Ω.bar := h.2.1.2.1 _ (List.mem_flatten.mpr
      ⟨[u k, z k, v k], List.mem_ofFn.mpr ⟨k, rfl⟩, by simp⟩)
    exact ⟨⟨(h.2.2.1 k).2.2.2.1, (h.2.2.1 k).2.2.1.symm, hx, hz⟩,
      (h.2.2.1 k).2.2.2.2.1⟩
  have between {k l : Fin m} (hne : k ≠ l) {w : V}
      (hk : w ∈ V(P k) ∪ V(Q k)) (hl : w ∈ V(P l) ∪ V(Q l)) : w = x := by
    by_contra hnx
    exact Set.disjoint_left.mp (h.2.2.2 hne) ⟨hk, hnx⟩ ⟨hl, hnx⟩
  have disP {k l : Fin m} (hne : k ≠ l) :
      Disjoint V(P k) (V(P l) ∪ V(Q l)) := Set.disjoint_left.mpr fun _ hk hl =>
    (h.2.2.1 k).2.1 (between hne (Or.inl hk) hl ▸ hk)
  have disQ {k l : Fin m} (hne : k ≠ l) :
      Disjoint (V(Q k) \ {z k, x}) (V(P l) ∪ V(Q l)) :=
    Set.disjoint_left.mpr fun _ hk hl => hk.2 (Or.inr (between hne (Or.inr hk.1) hl))
  have hxi : x ∈ V(Q i) := (hQ i).1.1.left_mem
  have hxA : x ∉ V(A) := fun he => Set.disjoint_left.mp hi (Or.inl he) (Or.inr hxi)
  have hxB : x ∉ V(B) := fun he => Set.disjoint_left.mp hi (Or.inr he) (Or.inr hxi)
  have hxa : x ≠ a := fun he => hxA (he.symm ▸ hA.1.1.left_mem)
  have hxd : x ≠ d := fun he => hxB (he.symm ▸ hB.1.1.right_mem)
  have internal {R A B C D : Graph V E} {r s : V} (hR : IsBump S R r s)
      (hA : Disjoint (V(R) \ {r, s}) V(A)) (hB : Disjoint (V(R) \ {r, s}) V(B))
      (hC : Disjoint (V(R) \ {r, s}) V(C)) (hD : Disjoint (V(R) \ {r, s}) V(D)) :
      Disjoint (V(R) \ {r, s}) (V(A) ∪ V(B) ∪ (V(C) ∪ V(D)) ∪ S.Ω.bar) :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨hA, hB⟩, disjoint_union_right.mpr ⟨hC, hD⟩⟩,
      bump_internal_avoids_boundary hR⟩
  rcases horder with hc | hc | hc | hc | hc
  · exact Or.inr (Or.inr (Or.inr (doublecross_of_boundary_spokes (Or.inl rfl)
      (hc.sublist (by subsequence)) hA hB (hP i) (hQ i) (hQ j).1.1.symm
      hAB (h.2.2.1 i).2.2.2.2.2 hi
      ((hj.symm.mono_left subset_union_right).mono_left sdiff_subset) (disQ hij.symm))))
  · have hc' : S.Ω.reverse.IsClockwiseSeq [d, c, b, a, x, v j, z j, u j, z i] := by
      change S.Ω⁻¹.IsClockwiseSeq _
      simpa using (clockwise_reverse hc).sublist (by subsequence)
    exact Or.inr (Or.inr (Or.inr (doublecross_of_boundary_spokes (Or.inr rfl) hc'
      (bump_symm hB) (bump_symm hA) (bump_symm (hP j)) (hQ j) (hQ i).1.1.symm
      hAB.symm (h.2.2.1 j).2.2.2.2.2 (by rw [union_comm V(B) V(A)]; exact hj)
      (by rw [union_comm V(B) V(A)]; exact (hi.symm.mono_left subset_union_right).mono_left sdiff_subset)
      (disQ hij))))
  · apply Or.inl
    have hc' : S.Ω.IsClockwiseSeq
        ([u i, z i, v i, u j, z j, v j, a, x] ++ [b, c, d]) := hc
    have hc'' : S.Ω.IsClockwiseSeq
        ([u i, z i, v i] ++ [u j, z j, v j, a, x, b, c, d]) := hc
    have hc₁ := hc'.append_comm
    have hc₂ := hc''.append_comm
    refine turtle_of_split_neck (A := P j) (B := Q j) (C := B) (D := P i)
      (s := a) (w := x) (r := c) (t := z i) (p := d) (q := u i)
      (hc₂.sublist (by subsequence)) (hc₁.sublist (by subsequence))
      (clockwise_interval (hc₁.sublist (by subsequence)))
      (clockwise_interval (hc.sublist (by subsequence)))
      (clockwise_interval (hc.sublist (by subsequence)))
      (clockwise_interval (hc.sublist (by subsequence))) hxa.symm
      (hP j) (bump_symm (hQ j)) hB (bump_symm (hP i))
      (h.2.2.1 j).2.2.2.2.2
      (hj.symm.mono subset_union_left subset_union_right)
      ((disP hij.symm).mono_right subset_union_left)
      (hj.symm.mono subset_union_right subset_union_right)
      ((disP hij).symm.mono_left subset_union_right)
      (hi.mono subset_union_right subset_union_left)
      ?_ ?_ hA.1.1.symm (hQ i).1.1.symm ?_ ?_
    · exact ⟨x, Or.inr rfl, (h.2.2.1 j).2.1,
        clockwise_interval (hc₂.sublist (by subsequence))⟩
    · exact ⟨a, Or.inl rfl, fun he => Set.disjoint_left.mp hj (Or.inl hA.1.1.left_mem) (Or.inr he),
        clockwise_interval (hc₁.sublist (by subsequence))⟩
    · exact internal (bump_symm hA)
        ((hj.mono subset_union_left subset_union_left).mono_left sdiff_subset)
        ((hj.mono subset_union_left subset_union_right).mono_left sdiff_subset)
        (hAB.mono_left sdiff_subset)
        ((hi.mono subset_union_left subset_union_left).mono_left sdiff_subset)
    · exact internal (bump_symm (hQ i))
        ((disQ hij).mono_right subset_union_left)
        ((disQ hij).mono_right subset_union_right)
        ((hi.symm.mono subset_union_right subset_union_right).mono_left sdiff_subset)
        (((h.2.2.1 i).2.2.2.2.2).symm.mono_left sdiff_subset)
  · have hc' : S.Ω.IsClockwiseSeq ([u i, z i, v i] ++ [u j, z j, v j, a, b, x, c, d]) := hc
    have hc'' : S.Ω.IsClockwiseSeq [a, b, x, c, d, z i] := hc'.append_comm.sublist (by subsequence)
    right
    left
    refine ⟨![a, b, x], ![c, d, z i], ![A, B, Q i], ?_, ?_, ?_⟩
    · exact hc''.sublist (by subsequence)
    · intro k
      fin_cases k
      · exact hA
      · exact hB
      · exact hQ i
    · have hAQ := hi.mono subset_union_left subset_union_right
      have hBQ := hi.mono subset_union_right subset_union_right
      intro k l hkl
      fin_cases k <;> fin_cases l <;>
        first
        | exact (hkl rfl).elim
        | assumption
        | exact hAB.symm
        | exact hAQ.symm
        | exact hBQ.symm
  · apply Or.inl
    have hc' : S.Ω.IsClockwiseSeq
        ([u i, z i, v i, u j, z j, v j, a, b, c] ++ [x, d]) := hc
    have hc'' : S.Ω.IsClockwiseSeq
        ([u i, z i, v i] ++ [u j, z j, v j, a, b, c, x, d]) := hc
    have hc''' : S.Ω.IsClockwiseSeq
        ([u i, z i, v i, u j, z j, v j, a, b] ++ [c, x, d]) := hc
    have hc₁ := hc'.append_comm
    have hc₂ := hc''.append_comm
    have hc₃ := hc'''.append_comm
    refine turtle_of_split_neck (A := Q i) (B := P i) (C := P j) (D := A)
      (s := x) (w := d) (r := z j) (t := b) (p := v j) (q := a)
      (hc₁.sublist (by subsequence)) (hc₂.sublist (by subsequence))
      (clockwise_interval (hc.sublist (by subsequence)))
      (clockwise_interval (hc.sublist (by subsequence)))
      (clockwise_interval (hc₃.sublist (by subsequence)))
      (clockwise_interval (hc₃.sublist (by subsequence))) hxd
      (hQ i) (hP i) (hP j) (bump_symm hA)
      (h.2.2.1 i).2.2.2.2.2.symm
      ((disP hij.symm).symm.mono_left subset_union_right)
      (hi.symm.mono subset_union_right subset_union_left)
      ((disP hij).mono_right subset_union_left)
      (hi.symm.mono subset_union_left subset_union_left)
      (hj.symm.mono subset_union_left subset_union_left)
      ?_ ?_ (hQ j).1.1.symm hB.1.1 ?_ ?_
    · exact ⟨d, Or.inr rfl, fun he => Set.disjoint_left.mp hi (Or.inr hB.1.1.right_mem) (Or.inr he),
        clockwise_interval (hc₁.sublist (by subsequence))⟩
    · exact ⟨x, Or.inl rfl, (h.2.2.1 i).2.1,
        clockwise_interval (hc₂.sublist (by subsequence))⟩
    · exact internal (bump_symm (hQ j))
        ((disQ hij.symm).mono_right subset_union_right)
        ((disQ hij.symm).mono_right subset_union_left)
        ((h.2.2.1 j).2.2.2.2.2.symm.mono_left sdiff_subset)
        ((hj.symm.mono subset_union_right subset_union_left).mono_left sdiff_subset)
    · exact internal hB
        ((hi.mono subset_union_right subset_union_right).mono_left sdiff_subset)
        ((hi.mono subset_union_right subset_union_left).mono_left sdiff_subset)
        ((hj.mono subset_union_right subset_union_left).mono_left sdiff_subset)
        (hAB.symm.mono_left sdiff_subset)

end Paper2.ExtKNTW18
