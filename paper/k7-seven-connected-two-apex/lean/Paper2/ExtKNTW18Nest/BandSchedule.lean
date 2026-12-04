module

public import Paper2.ExtKNTW18Leaps
import GraphMinor.GM16.ProperBridgeIntersections

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18Leaps

variable {V E : Type}

/-- Two distinct feet of a bridge are joined within it by a path
whose internal vertices avoid the graph bridged. -/
theorem path_in_bridge {G H B : Graph V E} (hB : GM14.IsBridge G H B) {a b : V}
    (ha : a ∈ V(B) ∩ V(H)) (hb : b ∈ V(B) ∩ V(H)) (hab : a ≠ b) :
    ∃ P, IsGraphPathWithEnds B P a b ∧ V(P) ⊆ (V(B) \ V(H)) ∪ {a, b} := by
  rcases hB.2.2 with ⟨e, _, u, _, v, _, huv, hV, hE⟩ | ⟨C, hC, hV, hE⟩
  · have heB : e ∈ E(B) := hE ▸ mem_singleton e
    have hlink := (hB.2.1.isLink_iff heB).mpr huv
    have hab' : B.IsLink e a b := by
      rcases hV ▸ ha.1 with rfl | rfl <;> rcases hV ▸ hb.1 with rfl | rfl
      · exact (hab rfl).elim
      · exact hlink
      · exact hlink.symm
      · exact (hab rfl).elim
    obtain ⟨P, hP, hPV, _⟩ := exists_isGraphPathWithEnds_of_walk
      (GraphWalk.cons hab' (GraphWalk.nil hab'.right_mem))
    refine ⟨P, hP, ?_⟩
    intro w hw
    exact Or.inr (by simpa using hPV hw)
  · have hdel : C ≤ G := hC.1.trans (deleteVertices_le _ _)
    have havoid (x : V) (hx : x ∈ V(C)) : x ∉ V(H) := (hC.1.vertexSet_mono hx).2
    have hattach {u : V} (hu : u ∈ V(B) ∩ V(H)) :
        ∃ x ∈ V(C), ∃ e, B.IsLink e x u := by
      rcases hV ▸ hu.1 with h | ⟨_, e, he, x, hx, hlink⟩
      · exact (havoid u h hu.2).elim
      · have heB : e ∈ E(B) := hE ▸ Or.inr ⟨he, x, hx, u, hu.2, hlink⟩
        exact ⟨x, hx, e, (hB.2.1.isLink_iff heB).mpr hlink⟩
    obtain ⟨x, hx, e, he⟩ := hattach ha
    obtain ⟨y, hy, f, hf⟩ := hattach hb
    have hCB : C ≤ B := by
      refine (Compatible.of_le_le hdel hB.2.1).le_iff.mpr ⟨?_, ?_⟩
      · exact hV ▸ subset_union_left
      · exact hE ▸ subset_union_left
    obtain ⟨W⟩ := hC.2.1.2 x hx y hy
    obtain ⟨W', hW, _⟩ := exists_walk_up_of_le hCB W
    let L := GraphWalk.cons he.symm (W'.append (GraphWalk.cons hf (GraphWalk.nil hf.right_mem)))
    have hL : L.support = a :: (W.support ++ [b]) := by
      simp [L, GraphWalk.support_append, hW]
    obtain ⟨P, hP, hPV, _⟩ := exists_isGraphPathWithEnds_of_walk L
    refine ⟨P, hP, ?_⟩
    intro w hw
    have hwL := hPV hw
    rw [mem_ofPred_eq, hL] at hwL
    rcases List.mem_cons.mp hwL with rfl | hwL
    · exact Or.inr (mem_insert _ _)
    rcases List.mem_append.mp hwL with hwW | hwB
    · have hwC := W.mem_vertexSet_of_mem_support hwW
      exact Or.inl ⟨hCB.vertexSet_mono hwC, havoid w hwC⟩
    · exact Or.inr (mem_insert_of_mem _ (List.mem_singleton.mp hwB))

/-- Alternating boundary paths in a disc must meet. The cyclic order may
be read in either orientation for this property. -/
def BandPathsIntersect (B : Society V E) : Prop :=
  ∀ ⦃P Q : Graph V E⦄ ⦃a b c d : V⦄, IsGraphPathWithEnds B.G P a b →
    IsGraphPathWithEnds B.G Q c d → B.Ω.Crosses a b c d → (V(P) ∩ V(Q)).Nonempty

private theorem ordered_blocks_with_contacts {ι : Type} {p q : ℕ}
    (old : ι → Set (Fin (p + 1))) (new : ι → Set (Fin (q + 1)))
    (hone : ∀ C i j, i ∈ new C → j ∈ new C → i = j)
    (horder : ∀ {C D i j x y}, C ≠ D → i ∈ new C → j ∈ new D → i < j →
      x ∈ old C → y ∈ old D → x ≤ y)
    (hskip : ∀ {C D x y z}, C ≠ D → new C = ∅ → (new D).Nonempty →
      x ∈ old C → z ∈ old C → y ∈ old D → x < y → y < z → False) :
    ∃ (b : Fin (q + 1) → Fin (p + 1)) (home : ι → Fin (q + 1)),
      Monotone b ∧ b (Fin.last q) = Fin.last p ∧
      (∀ C i, i ∈ new C → home C = i) ∧
      (∀ C j, j ∈ old C → j ≤ b (home C) ∧ ∀ k < home C, b k ≤ j) ∧
      ∀ i, i ≠ Fin.last q → b i = 0 ∨ ∃ C k, k ≤ i ∧ k ∈ new C ∧ b i ∈ old C := by
  classical
  let reaches (i : Fin (q + 1)) (x : Fin (p + 1)) :=
    ∃ C k, k ≤ i ∧ k ∈ new C ∧ x ∈ old C
  let F (i : Fin (q + 1)) := insert 0 (Finset.univ.filter fun x => i = Fin.last q ∨ reaches i x)
  have hF (i : Fin (q + 1)) : (F i).Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let b (i : Fin (q + 1)) := (F i).max' (hF i)
  have hmem (i : Fin (q + 1)) (x : Fin (p + 1)) :
      x ∈ F i ↔ x = 0 ∨ i = Fin.last q ∨ reaches i x := by simp [F]
  have hb (i : Fin (q + 1)) : b i ∈ F i := (F i).max'_mem (hF i)
  have hbound {i : Fin (q + 1)} {x : Fin (p + 1)} (hx : x ∈ F i) : x ≤ b i :=
    (F i).le_max' x hx
  have hlast : b (Fin.last q) = Fin.last p :=
    le_antisymm (Fin.le_last _) (hbound ((hmem _ _).mpr (Or.inr (Or.inl rfl))))
  have hmono : Monotone b := by
    intro i i' hii
    apply hbound
    rcases (hmem _ _).mp (hb i) with h | h | ⟨C, k, hki, hC, hx⟩
    · exact (hmem _ _).mpr (Or.inl h)
    · have hi' : i' = Fin.last q := le_antisymm (Fin.le_last _) (h ▸ hii)
      exact (hmem _ _).mpr (Or.inr (Or.inl hi'))
    · exact (hmem _ _).mpr (Or.inr (Or.inr ⟨C, k, hki.trans hii, hC, hx⟩))
  have hhome (C : ι) :
      ∃ i, (∀ j ∈ new C, i = j) ∧
        ∀ x ∈ old C, x ≤ b i ∧ ∀ k < i, b k ≤ x := by
    rcases (new C).eq_empty_or_nonempty with hC | ⟨i, hi⟩
    · rcases (old C).eq_empty_or_nonempty with hL | hL
      · simp [hC, hL]
      · let L := (toFinite (old C)).toFinset
        have hLm (x : Fin (p + 1)) : x ∈ L ↔ x ∈ old C := Finite.mem_toFinset _
        have hLn : L.Nonempty := by
          obtain ⟨x, hx⟩ := hL
          exact ⟨x, (hLm _).mpr hx⟩
        let z := L.max' hLn
        have hz : z ∈ old C := (hLm _).mp (L.max'_mem hLn)
        let A := Finset.univ.filter fun i => z ≤ b i
        have hA : A.Nonempty := ⟨Fin.last q, by simp [A, hlast, Fin.le_last]⟩
        let i := A.min' hA
        have hi : z ≤ b i := (Finset.mem_filter.mp (A.min'_mem hA)).2
        refine ⟨i, by simp [hC], fun x hx => ⟨(L.le_max' _ ((hLm _).mpr hx)).trans hi, ?_⟩⟩
        intro k hk
        by_contra! hbk
        have hkz : b k < z := by
          by_contra! he
          exact hk.not_ge (A.min'_le k (by simpa [A] using he))
        rcases (hmem _ _).mp (hb k) with h | h | ⟨D, l, _, hl, hD⟩
        · exact (Fin.zero_le x).not_gt (h ▸ hbk)
        · exact (Fin.le_last i).not_gt (h ▸ hk)
        · have hne : C ≠ D := fun he => by simp [← he, hC] at hl
          exact hskip hne hC ⟨l, hl⟩ hx hz hD hbk hkz
    · refine ⟨i, fun j hj => hone C i j hi hj, fun x hx => ⟨?_, ?_⟩⟩
      · exact hbound ((hmem _ _).mpr (Or.inr (Or.inr ⟨C, i, le_rfl, hi, hx⟩)))
      · intro k hk
        rcases (hmem _ _).mp (hb k) with h | h | ⟨D, j, hj, hD, hy⟩
        · exact h.symm ▸ Fin.zero_le x
        · exact ((Fin.le_last i).not_gt (h ▸ hk)).elim
        · have hji := hj.trans_lt hk
          have hne : D ≠ C := fun he => hji.ne (hone C j i (he ▸ hD) hi)
          exact horder hne hD hi hji hy hx
  choose home hnew hold using hhome
  refine ⟨b, home, hmono, hlast, hnew, hold, fun i hi => ?_⟩
  exact ((hmem _ _).mp (hb i)).imp_right (fun h => h.resolve_left hi)

/-- A rural band has a two-vertex gap budget if every path between distinct
internal new-bank vertices with no other boundary vertices uses a new-bank
edge. The two common ends are treated as old ports when assigning bridges. -/
theorem band_schedule_of_no_bank_chord {B : Society V E} (hB : BandPathsIntersect B)
    {p q : ℕ} (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (hs : Function.Injective s) (hr : Function.Injective r)
    (hbar : B.Ω.bar = range s ∪ range r)
    (hfirst : s 0 = r 0) (hlast : s (Fin.last p) = r (Fin.last q))
    (hcommon : ∀ j i, s j = r i → (j = 0 ∧ i = 0) ∨ (j = Fin.last p ∧ i = Fin.last q))
    (hcross₁ : ∀ {i j x y}, i ≠ 0 → i ≠ Fin.last q → j ≠ 0 → j ≠ Fin.last q → i < j → y < x →
      Disjoint ({r i, s x} : Set V) {r j, s y} → B.Ω.Crosses (r i) (s x) (r j) (s y))
    (hcross₂ : ∀ {i x y z}, i ≠ 0 → i ≠ Fin.last q → x < y → y < z →
      Disjoint ({s x, s z} : Set V) {r i, s y} → B.Ω.Crosses (s x) (s z) (r i) (s y))
    {R : Graph V E} (hR : R ≤ B.G) (hRV : V(R) ⊆ range r)
    (hRE : ∀ e ∈ E(R), ∃ i : Fin (q + 1), ∀ v, B.G.Inc e v →
      ∃ j, r j = v ∧ (j = i ∨ j.val + 1 = i.val))
    (hchord : ∀ {P : Graph V E} {i j : Fin (q + 1)},
      i ≠ 0 → i ≠ Fin.last q → j ≠ 0 → j ≠ Fin.last q → i ≠ j →
      IsGraphPathWithEnds B.G P (r i) (r j) →
      V(P) ⊆ (V(B.G) \ B.Ω.bar) ∪ {r i, r j} → ¬ Disjoint E(P) E(R)) :
    ∃ (b : Fin (q + 1) → Fin (p + 1)) (a : BoundaryArcs V q),
      Monotone b ∧ b (Fin.last q) = Fin.last p ∧ a.CoversEdges B.G ∧
      (∀ i, i ∈ a.slots (r i)) ∧
      (∀ j i, j ≤ b i → (∀ k < i, b k ≤ j) → i ∈ a.slots (s j)) ∧
      (∀ i, (a.traversers V(B.G) i).ncard ≤ 2) ∧
      a.traversers V(B.G) (Fin.last q) = ∅ ∧
      ∀ i, i ≠ Fin.last q → b i = 0 ∨
        ∃ j P, j ≠ 0 ∧ j ≠ Fin.last q ∧ j ≤ i ∧ IsGraphPathWithEnds B.G P (r j) (s (b i)) ∧
          V(P) ⊆ (V(B.G) \ B.Ω.bar) ∪ {r j, s (b i)} ∧ Disjoint E(P) E(R) := by
  classical
  let H₀ := Graph.noEdge B.Ω.bar E
  have hH₀ : H₀ ≤ B.G := noEdge_le_iff.mpr B.bar_subset
  let H := subgraphUnion B.G H₀ R
  have hH : H ≤ B.G := subgraphUnion_le hH₀ hR
  have hHV : V(H) = B.Ω.bar := by
    rw [vertexSet_subgraphUnion, vertexSet_noEdge]
    exact union_eq_left.mpr (hRV.trans (hbar ▸ subset_union_right))
  have hHE : E(H) = E(R) := by rw [edgeSet_subgraphUnion hH₀ hR, edgeSet_noEdge, empty_union]
  let Pieces := {W : Set V // ∃ J, GM14.IsBridge B.G H J ∧ V(J) = W}
  let inside (J : Pieces) := J.val \ B.Ω.bar
  let feet (J : Pieces) := J.val ∩ B.Ω.bar
  have hp (J : Pieces) {a b : V} (ha : a ∈ feet J) (hb : b ∈ feet J) (hab : a ≠ b) :
      ∃ P, IsGraphPathWithEnds B.G P a b ∧ V(P) ⊆ inside J ∪ {a, b} ∧ Disjoint E(P) E(R) := by
    obtain ⟨J', hJ', hJV⟩ := J.property
    have hat (v : V) (hv : v ∈ feet J) : v ∈ V(J') ∩ V(H) :=
      ⟨hJV ▸ hv.1, hHV ▸ hv.2⟩
    obtain ⟨P, hP, hV⟩ := path_in_bridge hJ' (hat a ha) (hat b hb) hab
    exact ⟨P, hP.mono hJ'.2.1, by simpa only [hJV, hHV] using hV,
      hHE ▸ (GM16.isBridge_disjoint_edgeSet hJ').mono_left hP.le.edgeSet_mono⟩
  have hd : Pairwise fun J K : Pieces => Disjoint (inside J) (inside K) := by
    intro J K hJK
    rw [Set.disjoint_left]
    intro v hvJ hvK
    obtain ⟨J', hJ', hJV⟩ := J.property
    obtain ⟨K', hK', hKV⟩ := K.property
    have h := (GM16.isBridge_vertexSet_eq_of_inter hJ' hK').1 v
      ⟨hJV ▸ hvJ.1, hKV ▸ hvK.1⟩ (hHV ▸ hvJ.2)
    exact hJK (Subtype.ext (hJV.symm.trans (h.trans hKV)))
  let old (J : Pieces) := s ⁻¹' feet J
  let new (J : Pieces) := {i : Fin (q + 1) | i ≠ 0 ∧ i ≠ Fin.last q ∧ r i ∈ feet J}
  have hone : ∀ J i j, i ∈ new J → j ∈ new J → i = j := by
    intro J i j hi hj
    by_contra hne
    obtain ⟨P, hP, hV, hE⟩ := hp J hi.2.2 hj.2.2 (hr.ne hne)
    apply hchord hi.1 hi.2.1 hj.1 hj.2.1 hne hP _ hE
    refine hV.trans (union_subset_union ?_ Subset.rfl)
    obtain ⟨J', hJ', hJV⟩ := J.property
    exact sdiff_le_sdiff_right (hJV ▸ hJ'.2.1.vertexSet_mono)
  have hsep {i : Fin (q + 1)} (hi : i ≠ 0) (hi' : i ≠ Fin.last q) (j : Fin (p + 1)) :
      r i ≠ s j := fun h => (hcommon j i h.symm).elim (fun h => hi h.2) (fun h => hi' h.2)
  have huncross {J K : Pieces} (hJK : J ≠ K) {a b c d : V}
      (ha : a ∈ feet J) (hb : b ∈ feet J) (hc : c ∈ feet K) (hd' : d ∈ feet K)
      (hab : a ≠ b) (hcd : c ≠ d) (hends : Disjoint ({a, b} : Set V) {c, d}) :
      ¬ B.Ω.Crosses a b c d := by
    intro h
    obtain ⟨P, hP, hVP, _⟩ := hp J ha hb hab
    obtain ⟨Q, hQ, hVQ, _⟩ := hp K hc hd' hcd
    have hdis : Disjoint (inside J ∪ {a, b}) (inside K ∪ {c, d}) :=
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hd hJK,
        disjoint_sdiff_left.mono_right (pair_subset hc.2 hd'.2)⟩,
        disjoint_union_right.mpr ⟨disjoint_sdiff_left.symm.mono_left (pair_subset ha.2 hb.2), hends⟩⟩
    exact (hdis.mono hVP hVQ).le_bot (hB hP hQ h).some_mem |>.elim
  obtain ⟨b, loc, hb, hbLast, hloc, hold, hreach⟩ := ordered_blocks_with_contacts old new hone (by
    intro J K i j x y hJK hi hj hij hx hy
    by_contra! hyx
    have hsx := hsep hi.1 hi.2.1 x
    have hsy := hsep hj.1 hj.2.1 y
    have he : Disjoint ({r i, s x} : Set V) {r j, s y} := by
      simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨⟨hr.ne hij.ne, hsep hi.1 hi.2.1 y⟩, (hsep hj.1 hj.2.1 x).symm, hs.ne hyx.ne.symm⟩
    exact huncross hJK hi.2.2 hx hj.2.2 hy hsx hsy he
      (hcross₁ hi.1 hi.2.1 hj.1 hj.2.1 hij hyx he)) (by
    intro J K x y z hJK _ hnew hx hz hy hxy hyz
    obtain ⟨i, hi⟩ := hnew
    have he : Disjoint ({s x, s z} : Set V) {r i, s y} := by
      simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨⟨(hsep hi.1 hi.2.1 x).symm, hs.ne hxy.ne⟩,
        (hsep hi.1 hi.2.1 z).symm, hs.ne hyz.ne.symm⟩
    exact huncross hJK hx hz hi.2.2 hy (hs.ne (hxy.trans hyz).ne) (hsep hi.1 hi.2.1 y)
      he (hcross₂ hi.1 hi.2.1 hxy hyz he))
  have hinterior (v : V) (hv : v ∈ V(B.G) \ B.Ω.bar) : ∃ J : Pieces, v ∈ inside J := by
    obtain ⟨J, hJ, hvJ⟩ := GM16.exists_bridge_of_mem_vertexSet hH hv.1 (hHV ▸ hv.2)
    exact ⟨⟨V(J), J, hJ, rfl⟩, hvJ, hv.2⟩
  let home (v : V) := if hv : v ∈ V(B.G) \ B.Ω.bar then loc ((hinterior v hv).choose) else 0
  have hhome (v : V) (J : Pieces) (hv : v ∈ V(B.G) \ B.Ω.bar) (hJ : v ∈ inside J) :
      home v = loc J := by
    simp only [home, hv, dite_true]
    congr 1
    by_contra h
    exact Set.disjoint_left.mp (hd h) (hinterior v hv).choose_spec hJ
  have hsr : range s ⊆ V(B.G) := (hbar ▸ subset_union_left).trans B.bar_subset
  have hrr : range r ⊆ V(B.G) := (hbar ▸ subset_union_right).trans B.bar_subset
  have hedge (e : E) (he : e ∈ E(B.G)) : ∃ i : Fin (q + 1), ∀ v, B.G.Inc e v →
      (∃ j, s j = v ∧ j ≤ b i ∧ ∀ k < i, b k ≤ j) ∨
      (∃ j, r j = v ∧ (j = i ∨ j.val + 1 = i.val)) ∨
      (v ∉ range s ∧ v ∉ range r ∧ home v = i) := by
    by_cases heR : e ∈ E(R)
    · obtain ⟨i, hi⟩ := hRE e heR
      exact ⟨i, fun v hv => Or.inr (Or.inl (hi v hv))⟩
    obtain ⟨J', hJ', heJ⟩ := GM16.exists_bridge_of_mem_edgeSet hH he (hHE ▸ heR)
    let J : Pieces := ⟨V(J'), J', hJ', rfl⟩
    refine ⟨loc J, fun v hv => ?_⟩
    have hvJ : v ∈ V(J') := by
      obtain ⟨x, y, hxy⟩ := J'.exists_isLink_of_mem_edgeSet heJ
      rcases (isLink_iff_inc.mp (hxy.mono hJ'.2.1)).2.2 v hv with rfl | rfl
      · exact hxy.left_mem
      · exact hxy.right_mem
    by_cases hvbar : v ∈ B.Ω.bar
    · by_cases hvs : v ∈ range s
      · obtain ⟨j, rfl⟩ := hvs
        exact Or.inl ⟨j, rfl, hold J j ⟨hvJ, hvbar⟩⟩
      · obtain ⟨j, rfl⟩ := (show v ∈ range s ∪ range r from hbar ▸ hvbar).resolve_left hvs
        have hj₀ : j ≠ 0 := fun h => hvs ⟨0, hfirst.trans (congrArg r h.symm)⟩
        have hjL : j ≠ Fin.last q := fun h => hvs ⟨Fin.last p, hlast.trans (congrArg r h.symm)⟩
        exact Or.inr (Or.inl ⟨j, rfl, Or.inl (hloc J j ⟨hj₀, hjL, hvJ, hvbar⟩).symm⟩)
    · exact Or.inr (Or.inr ⟨fun h => hvbar (hbar ▸ Or.inl h), fun h => hvbar (hbar ▸ Or.inr h),
        hhome v J ⟨hv.vertex_mem, hvbar⟩ ⟨hvJ, hvbar⟩⟩)
  obtain ⟨a, ha, har, has, hload, hzero⟩ := BoundaryArcs.band_schedule
    s r hs hr hsr hrr b hb hbLast (by
      intro j i he
      rcases hcommon j i he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Fin.zero_le _, fun k hk => (Fin.not_lt_zero k hk).elim⟩
      · exact ⟨hbLast.symm.le, fun k _ => Fin.le_last _⟩) home hedge
  refine ⟨b, a, hb, hbLast, ha, har, has, ?_, hzero, ?_⟩
  · intro i
    exact (ncard_le_ncard (hload i) ((finite_singleton _).insert _)).trans
      (by simpa only [ncard_singleton] using ncard_insert_le (s (b i)) ({r i} : Set V))
  · intro i hi
    refine (hreach i hi).imp_right ?_
    rintro ⟨J, j, hji, hj, hbj⟩
    obtain ⟨P, hP, hPV, hPE⟩ := hp J hj.2.2 hbj (hsep hj.1 hj.2.1 _)
    obtain ⟨J', hJ', hJV⟩ := J.property
    exact ⟨j, P, hj.1, hj.2.1, hji, hP,
      hPV.trans (union_subset_union (sdiff_le_sdiff_right (hJV ▸ hJ'.2.1.vertexSet_mono)) Subset.rfl),
      hPE⟩

end Paper2.ExtKNTW18Nest
