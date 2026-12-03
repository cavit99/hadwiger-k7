module

public import Paper2.HighTangle.LadderAssembly

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

private theorem arc_from_ordered_feet {v : V} (C : G.Walk v v) (hc : C.IsCycle)
    (pos : Fin 104 → ℕ) (hpos : StrictMono pos ∨ StrictAnti pos) (hl : ∀ i, pos i < C.length) :
    ∃ (A : G.Walk (C.getVert (pos 0)) (C.getVert (pos 103))) (k : Fin 104 → ℕ),
      A.IsPath ∧ StrictMono k ∧ (∀ i, k i ≤ A.length ∧ A.getVert (k i) = C.getVert (pos i)) ∧
      walkVertices A = cycleInterval C (min (pos 0) (pos 103)) (max (pos 0) (pos 103)) := by
  have hi (i : Fin 104) : (0 : Fin 104) ≤ i ∧ i ≤ (103 : Fin 104) := by omega
  rcases hpos with h | h
  · have h₁ := h.monotone (hi 103).1
    obtain ⟨A, ha, hlen, hvert, hverts⟩ := indexed_cycle_arc C hc h₁ (hl 103)
    refine ⟨A, fun i => pos i - pos 0, ha, ?_, ?_, ?_⟩
    · intro i j hij
      have h₀ := h.monotone (hi i).1
      have hlt := h hij
      change pos i - pos 0 < pos j - pos 0
      omega
    · intro i
      have h₀ := h.monotone (hi i).1
      have h' := h.monotone (hi i).2
      have hk : pos i - pos 0 ≤ A.length := by omega
      exact ⟨hk, by rw [hvert _ hk, Nat.add_sub_of_le h₀]⟩
    · simpa only [min_eq_left h₁, max_eq_right h₁] using hverts
  · have h₁ := h.antitone (hi 103).1
    obtain ⟨A, ha, hlen, hvert, hverts⟩ := indexed_cycle_arc C hc h₁ (hl 0)
    refine ⟨A.reverse, fun i => pos 0 - pos i, ha.reverse, ?_, ?_, ?_⟩
    · intro i j hij
      have h₀ := h.antitone (hi i).1
      have hlt := h hij
      change pos 0 - pos i < pos 0 - pos j
      omega
    · intro i
      have h₀ := h.antitone (hi i).1
      have h' := h.antitone (hi i).2
      refine ⟨?_, ?_⟩
      · change pos 0 - pos i ≤ A.reverse.length
        rw [Walk.length_reverse, hlen]
        omega
      · change A.reverse.getVert (pos 0 - pos i) = C.getVert (pos i)
        rw [Walk.getVert_reverse, show A.length - (pos 0 - pos i) = pos i - pos 103 by omega,
          hvert _ (by omega), Nat.add_sub_of_le h']
    · simpa [walkVertices, min_eq_right h₁, max_eq_left h₁] using hverts

private theorem separated_cycle_intervals {v : V} {C : G.Walk v v} (hc : C.IsCycle)
    {a b c d : ℕ} (hb : b < C.length) (hd : d < C.length) (hbc : b < c) :
    Disjoint (cycleInterval C a b) (cycleInterval C c d) := by
  refine Set.disjoint_left.2 ?_
  rintro x ⟨i, hi, rfl⟩ ⟨j, hj, he⟩
  have h := cycle_vertex_inj hc (hi.2.trans_lt hb) (hj.2.trans_lt hd) he.symm
  have hilt := hi.2.trans_lt (hbc.trans_le hj.1)
  exact hilt.ne h

/-- The nested-interval alternative of Lemma 4.8 after ordering the selected
feet on the two working cycles. Close the two separated pairs of matching
arcs along the extreme rails, then assemble all marked rungs. -/
theorem ladder_of_nested_intervals {x y : V} (C : G.Walk x x) (D : G.Walk y y)
    (hc : C.IsCycle) (hd : D.IsCycle) (hCD : Disjoint (walkVertices C) (walkVertices D))
    (p q : Fin 2 → Fin 104 → ℕ)
    (hp₀ : StrictMono (p 0)) (hp₁ : StrictAnti (p 1))
    (hq₀ : StrictMono (q 0)) (hq₁ : StrictAnti (q 1))
    (hp : ∀ s i, p s i < C.length) (hq : ∀ s i, q s i < D.length)
    (hpc : p 0 103 < p 1 103) (hqd : q 0 103 < q 1 103)
    (rail : ∀ (a : Fin 2 × Fin 104), G.Walk (C.getVert (p a.1 a.2)) (D.getVert (q a.1 a.2)))
    (hr : ∀ a, (rail a).IsPath)
    (hrd : Pairwise fun a b => Disjoint (walkVertices (rail a)) (walkVertices (rail b)))
    (hrout : ∀ a, Disjoint (walkInterior (rail a)) (walkVertices C ∪ walkVertices D))
    (rung : ∀ i, G.Walk (C.getVert (p 0 i)) (C.getVert (p 1 i)))
    (hs : ∀ i, (rung i).IsPath)
    (hsd : Pairwise fun i j => Disjoint (walkVertices (rung i)) (walkVertices (rung j)))
    (hsout : ∀ i, Disjoint (walkInterior (rung i)) (walkVertices C ∪ walkVertices D))
    (hsrail : ∀ i a, Disjoint (walkInterior (rung i)) (walkVertices (rail a)))
    (centre : Fin 104 → V) (hcentre : ∀ i, centre i ∈ walkInterior (rung i)) :
    ∃ S : LadderSubdivision G, (∀ i, centre i ∈ S.interior (.rung i)) ∧
      S.carrier.verts ⊆ (walkVertices C ∪ walkVertices D) ∪
        ((⋃ a, walkVertices (rail a)) ∪ ⋃ i, walkVertices (rung i)) := by
  classical
  have hpm (s : Fin 2) : StrictMono (p s) ∨ StrictAnti (p s) := by
    fin_cases s
    · exact Or.inl hp₀
    · exact Or.inr hp₁
  have hqm (s : Fin 2) : StrictMono (q s) ∨ StrictAnti (q s) := by
    fin_cases s
    · exact Or.inl hq₀
    · exact Or.inr hq₁
  choose A k ha hk hAk hAv using fun s => arc_from_ordered_feet C hc (p s) (hpm s) (hp s)
  choose B _ hb _ _ hBv using fun s => arc_from_ordered_feet D hd (q s) (hqm s) (hq s)
  have sub_cycle {v : V} (T : G.Walk v v) (i j : ℕ) : cycleInterval T i j ⊆ walkVertices T := by
    rintro _ ⟨k, _, rfl⟩
    exact T.getVert_mem_support k
  have hAC (s) : walkVertices (A s) ⊆ walkVertices C := by rw [hAv]; exact sub_cycle C _ _
  have hBD (s) : walkVertices (B s) ⊆ walkVertices D := by rw [hBv]; exact sub_cycle D _ _
  have hAB (s t) : Disjoint (walkVertices (A s)) (walkVertices (B t)) := hCD.mono (hAC s) (hBD t)
  have noCross (s : Fin 2) : (s, (0 : Fin 104)) ≠ (s, 103) := by
    intro he
    have hh := congrArg Prod.snd he
    exact (show (0 : Fin 104) ≠ 103 by decide) hh
  have hrailEnds (s : Fin 2) (i : Fin 104) (hi : i = 0 ∨ i = 103) :
      walkVertices (rail (s, i)) ⊆
        walkInterior (rail (s, i)) ∪ (walkVertices (A s) ∪ walkVertices (B s)) := by
    intro v hv
    by_cases h : v ∈ ({C.getVert (p s i), D.getVert (q s i)} : Set V)
    · right
      rcases hi with rfl | rfl <;> rcases h with rfl | rfl
      · exact Or.inl (A s).start_mem_support
      · exact Or.inr (B s).start_mem_support
      · exact Or.inl (A s).end_mem_support
      · exact Or.inr (B s).end_mem_support
    · exact Or.inl ⟨hv, h⟩
  have hA01 : Disjoint (walkVertices (A 0)) (walkVertices (A 1)) := by
    rw [hAv, hAv]
    rw [min_eq_left (hp₀.monotone (by decide)), max_eq_right (hp₀.monotone (by decide)),
      min_eq_right (hp₁.antitone (by decide)), max_eq_left (hp₁.antitone (by decide))]
    exact separated_cycle_intervals hc (hp 0 103) (hp 1 0) hpc
  have hB01 : Disjoint (walkVertices (B 0)) (walkVertices (B 1)) := by
    rw [hBv, hBv]
    rw [min_eq_left (hq₀.monotone (by decide)), max_eq_right (hq₀.monotone (by decide)),
      min_eq_right (hq₁.antitone (by decide)), max_eq_left (hq₁.antitone (by decide))]
    exact separated_cycle_intervals hd (hq 0 103) (hq 1 0) hqd
  let span (s : Fin 2) := walkVertices (A s) ∪ walkVertices (B s)
  let ends (s : Fin 2) := walkVertices (rail (s, 0)) ∪ walkVertices (rail (s, 103))
  have hspan (s) : span s ⊆ walkVertices C ∪ walkVertices D := union_subset_union (hAC s) (hBD s)
  have span01 : Disjoint (span 0) (span 1) :=
    (hA01.union_right (hAB 0 1)).union_left ((hAB 1 0).symm.union_right hB01)
  have hends (s t : Fin 2) (h : Disjoint (span s) (span t)) : Disjoint (ends s) (span t) := by
    have one (i : Fin 104) (hi : i = 0 ∨ i = 103) :
        Disjoint (walkVertices (rail (s, i))) (span t) :=
      (((hrout (s, i)).mono_right (hspan t)).union_left h).mono_left (hrailEnds s i hi)
    exact (one 0 (Or.inl rfl)).union_left (one 103 (Or.inr rfl))
  have ends01 : Disjoint (ends 0) (ends 1) := by
    have one (i j : Fin 104) : Disjoint (walkVertices (rail (0, i))) (walkVertices (rail (1, j))) :=
      hrd (fun h => (show (0 : Fin 2) ≠ 1 by decide) (congrArg Prod.fst h))
    exact ((one 0 0).union_right (one 0 103)).union_left ((one 103 0).union_right (one 103 103))
  choose T hT hlen hvert hTv using fun s => close_rim_across_annulus (A s) (B s) (rail (s, 0))
    (rail (s, 103)) (ha s) (hb s) (hr _) (hr _) (hAB s s) (hrd (noCross s))
    ((hrout (s, 0)).mono_right (hspan s)) ((hrout (s, 103)).mono_right (hspan s))
  have hdisT : Pairwise fun s t => Disjoint (walkVertices (T s)) (walkVertices (T t)) := by
    have h : Disjoint (walkVertices (T 0)) (walkVertices (T 1)) := by
      rw [hTv, hTv]
      exact (span01.union_right (hends 1 0 span01.symm).symm).union_left
        ((hends 0 1 span01).union_right ends01)
    intro s t hne
    fin_cases s <;> fin_cases t
    · exact (hne rfl).elim
    · exact h
    · exact h.symm
    · exact (hne rfl).elim
  have hv (s i) : (T s).getVert (k s i) = C.getVert (p s i) :=
    (hvert s _ (hAk s i).1).trans (hAk s i).2
  let R (i : Fin 104) := (rung i).copy (hv 0 i).symm (hv 1 i).symm
  have hR (i) : walkVertices (R i) = walkVertices (rung i) := by
    ext v; simp [R, walkVertices]
  have hRi (i) : walkInterior (R i) = walkInterior (rung i) := by
    simp only [walkInterior, hR, hv]
  have hRout (i s) : Disjoint (walkInterior (R i)) (walkVertices (T s)) := by
    rw [hRi, hTv]
    exact ((hsout i).mono_right (hspan s)).union_right ((hsrail i (s, 0)).union_right (hsrail i (s, 103)))
  obtain ⟨S, hS, hcarrier⟩ := ladder_of_ordered_rims _ T hT hdisT k hk
    (fun s i => ((hAk s i).1).trans_lt (hlen s)) R (fun i => by simpa [R] using hs i)
    (fun i j h => by
      change Disjoint (walkVertices (R i)) (walkVertices (R j))
      rw [hR, hR]
      exact hsd h) hRout centre (fun i => hRi i ▸ hcentre i)
  refine ⟨S, hS, hcarrier.trans ?_⟩
  intro v hv
  rcases hv with hv | hv
  · obtain ⟨s, hvs⟩ := mem_iUnion.1 hv
    rw [hTv] at hvs
    rcases hvs with hs | hs
    · exact Or.inl (hspan s hs)
    · exact Or.inr (Or.inl (hs.elim (fun hi => mem_iUnion.2 ⟨(s, 0), hi⟩)
        (fun hj => mem_iUnion.2 ⟨(s, 103), hj⟩)))
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hv
    exact Or.inr (Or.inr (mem_iUnion.2 ⟨i, (Set.ext_iff.1 (hR i) v).1 hi⟩))

end Paper2.HighTangle
