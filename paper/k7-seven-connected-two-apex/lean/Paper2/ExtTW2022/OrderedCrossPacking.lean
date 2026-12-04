module

public import Paper2.Surfaces.TWRendition

public section

namespace Paper2.ExtTW2022

open Paper2.Surfaces Set SimpleGraph

/-- Two disjoint paths whose ends alternate in a linear listing of the rim. -/
structure OrderedCross {V : Type} (G : SimpleGraph V) (rim : Set V) (rank : V → ℕ) where
  a : V
  b : V
  c : V
  d : V
  p : G.Walk a c
  q : G.Walk b d
  p_path : p.IsPath
  q_path : q.IsPath
  disjoint : Disjoint (twWalkVertices p) (twWalkVertices q)
  a_mem : a ∈ rim
  b_mem : b ∈ rim
  c_mem : c ∈ rim
  d_mem : d ∈ rim
  ab : rank a < rank b
  bc : rank b < rank c
  cd : rank c < rank d

@[expose] def OrderedCross.vertices {V : Type} {G : SimpleGraph V} {rim : Set V} {rank : V → ℕ}
    (Q : OrderedCross G rim rank) : Set V := twWalkVertices Q.p ∪ twWalkVertices Q.q

private def rimPrefix {V : Type} (rim : Set V) (rank : V → ℕ) (i : ℕ) : Set V :=
  {v ∈ rim | rank v < i}

private def patch {V : Type} (G : SimpleGraph V) (U A : Set V) : Set V :=
  {v | ∃ x ∈ A, ∃ p : G.Walk x v, twWalkVertices p ⊆ U}

private theorem patch_subset {V : Type} {G : SimpleGraph V} {U A : Set V} :
    patch G U A ⊆ U := by
  rintro x ⟨_, _, p, hp⟩
  exact hp p.end_mem_support

private theorem walk_subset_patch {V : Type} {G : SimpleGraph V} {U A : Set V}
    {x y : V} (p : G.Walk x y) (hp : twWalkVertices p ⊆ U) {v : V}
    (hv : v ∈ p.support) (hV : v ∈ patch G U A) : twWalkVertices p ⊆ patch G U A := by
  classical
  obtain ⟨a, ha, w, hw⟩ := hV
  intro z hz
  let u := (p.takeUntil v hv).reverse
  let w' := p.takeUntil z hz
  refine ⟨a, ha, (w.append u).append w', ?_⟩
  intro b hb
  change b ∈ ((w.append u).append w').support at hb
  rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hb
  rcases hb with (hb | hb) | hb
  · exact hw hb
  · change b ∈ (p.takeUntil v hv).reverse.support at hb
    rw [Walk.support_reverse, List.mem_reverse] at hb
    exact hp (p.support_takeUntil_subset_support hv hb)
  · exact hp (p.support_takeUntil_subset_support hz hb)

private theorem patch_contains_walk {V : Type} {G : SimpleGraph V} {U A : Set V}
    {x y : V} (p : G.Walk x y) (hp : twWalkVertices p ⊆ U) (hx : x ∈ A) :
    twWalkVertices p ⊆ patch G U A :=
  walk_subset_patch p hp p.start_mem_support ⟨x, hx, Walk.nil, by
    intro z hz
    have he : z = x := by simpa [twWalkVertices] using hz
    exact hp (he.symm ▸ p.start_mem_support)⟩

private theorem patch_rim_subset {V : Type} {G : SimpleGraph V} {B U Z : Set V}
    {rank : V → ℕ} {k : ℕ}
    (hZ : ∀ ⦃x y⦄, x ∈ rimPrefix B rank k → y ∈ B \ rimPrefix B rank k →
      ∀ p : G.Walk x y, (twWalkVertices p ∩ Z).Nonempty) :
    patch G (U \ Z) (rimPrefix B rank k) ∩ B ⊆ rimPrefix B rank k := by
  rintro y ⟨⟨x, hx, p, hp⟩, hy⟩
  by_contra hn
  obtain ⟨v, hv, hvZ⟩ := hZ hx ⟨hy, hn⟩ p
  exact (hp hv).2 hvZ

/-- Prefix separators of order at most `d` give either `r + 1`
disjoint consecutive crosses or a set of at most `(2*d+1)*r`
vertices whose deletion kills every cross. The recursive side is
disjoint from the entire patch that supplies the preceding cross. -/
theorem ordered_crosses_or_small_deletion {V : Type} [Finite V]
    (G : SimpleGraph V) (B : Set V) (rank : V → ℕ) (hRank : InjOn rank B) (d : ℕ)
    (hCut : ∀ k, ∃ Z : Set V, Z.ncard ≤ d ∧
      ∀ ⦃x y⦄, x ∈ B → rank x < k → y ∈ B → k ≤ rank y →
        ∀ p : G.Walk x y, (twWalkVertices p ∩ Z).Nonempty) (r : ℕ) (U : Set V) :
    (∃ Z : Set V, Z.ncard ≤ (2 * d + 1) * r ∧
      ¬ ∃ C : OrderedCross G B rank, C.vertices ⊆ U \ Z) ∨
    ∃ C : Fin (r + 1) → OrderedCross G B rank,
      (∀ i, (C i).vertices ⊆ U) ∧ Pairwise (fun i j => Disjoint (C i).vertices (C j).vertices) ∧
      ∀ ⦃i j⦄, i < j → ∀ ⦃x y⦄, x ∈ (C i).vertices → x ∈ B →
        y ∈ (C j).vertices → y ∈ B → rank x < rank y := by
  classical
  have hCuts (k : ℕ) : ∃ Z : Set V, Z.ncard ≤ d ∧
      (∀ ⦃x y⦄, x ∈ rimPrefix B rank k → y ∈ B \ rimPrefix B rank k →
        ∀ p : G.Walk x y, (twWalkVertices p ∩ Z).Nonempty) ∧
      (B ⊆ rimPrefix B rank k → Z = ∅) := by
    by_cases h : B ⊆ rimPrefix B rank k
    · exact ⟨∅, by simp, fun _ y _ hy _ => (hy.2 (h hy.1)).elim, fun _ => rfl⟩
    · obtain ⟨Z, hZ, hSep⟩ := hCut k
      exact ⟨Z, hZ, fun _ _ hx hy p => hSep hx.1 hx.2 hy.1
        (by by_contra! h'; exact hy.2 ⟨hy.1, h'⟩) p, fun h' => (h h').elim⟩
  choose Z hZ hSep hEmpty using hCuts
  induction r generalizing U with
  | zero =>
    by_cases h : ∃ C : OrderedCross G B rank, C.vertices ⊆ U
    · obtain ⟨C, hC⟩ := h
      have hEq (i j : Fin (0 + 1)) : i = j := Fin.ext (by omega)
      exact Or.inr ⟨fun _ => C, fun _ => hC, fun i j hij => (hij (hEq i j)).elim,
        fun {i j} hij => ((hEq i j).not_lt hij).elim⟩
    · exact Or.inl ⟨∅, by simp, fun ⟨C, hC⟩ => h ⟨C, hC.trans sdiff_subset⟩⟩
  | succ r ih =>
    by_cases h : ∃ C : OrderedCross G B rank, C.vertices ⊆ U
    swap
    · exact Or.inl ⟨∅, by simp, fun ⟨C, hC⟩ => h ⟨C, hC.trans sdiff_subset⟩⟩
    let P (k : ℕ) := patch G (U \ Z k) (rimPrefix B rank k)
    have hSome : ∃ k, ∃ C : OrderedCross G B rank, C.vertices ⊆ P k := by
      obtain ⟨n, hn⟩ := (Set.toFinite (rank '' B)).bddAbove
      have hFull : B ⊆ rimPrefix B rank (n + 1) :=
        fun x hx => ⟨hx, Nat.lt_succ_of_le (hn (mem_image_of_mem _ hx))⟩
      have hFullZ := hEmpty _ hFull
      obtain ⟨C, hC⟩ := h
      refine ⟨n+1, C, union_subset ?_ ?_⟩
      · exact patch_contains_walk C.p (fun x hx => ⟨hC (Or.inl hx), by simp [hFullZ]⟩)
          (hFull C.a_mem)
      · exact patch_contains_walk C.q (fun x hx => ⟨hC (Or.inr hx), by simp [hFullZ]⟩)
          (hFull C.b_mem)
    let k := Nat.find hSome
    obtain ⟨C, hC⟩ := Nat.find_spec hSome
    have hRimP := patch_rim_subset (U := U) (hSep k)
    have hCD : rank C.d < k := (hRimP ⟨hC (Or.inr C.q.end_mem_support), C.d_mem⟩).2
    have hPos : 0 < k := by omega
    let U' := (U \ Z k) \ P k
    have hOutside (x : V) (hx : x ∈ U') (hb : x ∈ B) : k ≤ rank x := by
      by_contra! hl
      refine hx.2 ⟨x, ⟨hb, hl⟩, Walk.nil, fun v hv => ?_⟩
      have he : v = x := by simpa [twWalkVertices] using hv
      exact he.symm ▸ hx.1
    rcases ih U' with ⟨E, hE, hNo⟩ | ⟨Q, hQ, hDis, hOrder⟩
    · let pivot := {x ∈ B | rank x = k - 1}
      let D := (Z k ∪ Z (k - 1)) ∪ pivot ∪ E
      have hPivot : pivot.ncard ≤ 1 := ncard_le_one_iff_subsingleton.mpr
        fun x hx y hy => hRank hx.1 hy.1 (hx.2.trans hy.2.symm)
      have hSize : D.ncard ≤ (2 * d + 1) * (r + 1) := by
        calc
          D.ncard ≤ ((Z k ∪ Z (k - 1)) ∪ pivot).ncard + E.ncard := ncard_union_le _ _
          _ ≤ (Z k ∪ Z (k - 1)).ncard + pivot.ncard + E.ncard := by
            exact Nat.add_le_add_right (ncard_union_le _ _) _
          _ ≤ (2 * d + 1) * (r + 1) := by
            have h1 := ncard_union_le (Z k) (Z (k - 1))
            have h2 := hZ k
            have h3 := hZ (k - 1)
            rw [Nat.mul_succ]
            omega
      refine Or.inl ⟨D, hSize, fun ⟨K, hK⟩ => ?_⟩
      have hWithin {x y : V} (p : G.Walk x y) (hp : twWalkVertices p ⊆ U \ D) :
          twWalkVertices p ⊆ P k ∨ twWalkVertices p ⊆ U' \ E := by
        have hpU : twWalkVertices p ⊆ U \ Z k := fun _ hv =>
          ⟨(hp hv).1, fun hz => (hp hv).2 (Or.inl (Or.inl (Or.inl hz)))⟩
        by_cases hHit : (twWalkVertices p ∩ P k).Nonempty
        · obtain ⟨v, hv, hvP⟩ := hHit
          exact Or.inl (walk_subset_patch p hpU hv hvP)
        · exact Or.inr fun v hv => ⟨⟨hpU hv, fun hP => hHit ⟨v, hv, hP⟩⟩,
            fun hE => (hp hv).2 (Or.inr hE)⟩
      rcases hWithin K.p (fun _ hv => hK (Or.inl hv)) with hp | hp <;>
        rcases hWithin K.q (fun _ hv => hK (Or.inr hv)) with hq | hq
      · have hTrim {x y : V} (p : G.Walk x y) (hx : x ∈ B)
            (hp : twWalkVertices p ⊆ P k) (hp' : twWalkVertices p ⊆ U \ D) :
            twWalkVertices p ⊆ P (k - 1) := by
          have hk := (hRimP ⟨hp p.start_mem_support, hx⟩).2
          have hn : rank x ≠ k - 1 := fun he => (hp' p.start_mem_support).2
            (Or.inl (Or.inr ⟨hx, he⟩))
          exact patch_contains_walk p (fun _ hv => ⟨(hp' hv).1,
            fun hz => (hp' hv).2 (Or.inl (Or.inl (Or.inr hz)))⟩) ⟨hx, by omega⟩
        exact (Nat.find_min hSome (by omega : k - 1 < k))
          ⟨K, union_subset (hTrim K.p K.a_mem hp (fun _ hv => hK (Or.inl hv)))
            (hTrim K.q K.b_mem hq (fun _ hv => hK (Or.inr hv)))⟩
      · have h1 := (hRimP ⟨hp K.p.end_mem_support, K.c_mem⟩).2
        have h2 := hOutside K.b (hq K.q.start_mem_support).1 K.b_mem
        exact (Nat.not_lt_of_ge h2) (K.bc.trans h1)
      · have h1 := (hRimP ⟨hq K.q.start_mem_support, K.b_mem⟩).2
        have h2 := hOutside K.a (hp K.p.start_mem_support).1 K.a_mem
        exact (Nat.not_lt_of_ge h2) (K.ab.trans h1)
      · exact hNo ⟨K, union_subset hp hq⟩
    · have hCU : C.vertices ⊆ U := hC.trans (patch_subset.trans sdiff_subset)
      refine Or.inr ⟨Fin.cons C Q, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases hCU (fun j => ?_) i
        exact (hQ j).trans (sdiff_subset.trans sdiff_subset)
      · intro i j hij
        refine Fin.cases ?_ ?_ i j hij
        · intro j hj
          refine Fin.cases (fun he => (he rfl).elim) (fun a _ => ?_) j hj
          exact Set.disjoint_left.mpr fun v hv hw => ((hQ a) hw).2 (hC hv)
        · intro i j hij
          refine Fin.cases (fun _ => ?_) (fun j h' => ?_) j hij
          · exact Set.disjoint_left.mpr fun v hv hw => ((hQ i) hv).2 (hC hw)
          · exact hDis (fun he => h' (congrArg Fin.succ he))
      · intro i j hij
        refine Fin.cases ?_ ?_ i j hij
        · intro j hj
          refine Fin.cases (fun he => (lt_irrefl _ he).elim) (fun a _ => ?_) j hj
          intro x y hx hxB hy hyB
          exact ((hRimP ⟨hC hx, hxB⟩).2).trans_le (hOutside _ (hQ a hy) hyB)
        · intro i j hij
          refine Fin.cases (fun he => (Fin.not_lt_zero _ he).elim) (fun j he => ?_) j hij
          exact hOrder (Fin.succ_lt_succ_iff.mp he)

end Paper2.ExtTW2022
