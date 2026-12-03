module

public import Paper2.HighTangle.CycleSplice

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

/-- Attach pairwise disjoint rungs to connected blocks on the two rims.
Absorb each side of a rung up to its marked centre into the corresponding
rim block, so the centre stays available to the pinwheel theorem. -/
theorem marked_ladder_of_rim_blocks (S : LadderVertex → Set V)
    (hS : ∀ a, (G.induce (S a)).Connected) (hd : Pairwise fun a b => Disjoint (S a) (S b))
    (rim : ∀ s i, ∃ x ∈ S (s, i), ∃ y ∈ S (s, i + 1), G.Adj x y)
    (foot : LadderVertex → V) (hfoot : ∀ a, foot a ∈ S a)
    (R : ∀ i, G.Walk (foot (0, i)) (foot (1, i))) (hr : ∀ i, (R i).IsPath)
    (hrd : Pairwise fun i j => Disjoint (walkVertices (R i)) (walkVertices (R j)))
    (hra : ∀ i a, Disjoint (walkInterior (R i)) (S a))
    (centre : Fin 104 → V) (hcentre : ∀ i, centre i ∈ walkInterior (R i)) :
    ∃ M : MarkedLadderModel G, (∀ i, M.center i = centre i) ∧
      ((⋃ a, M.bag a) ∪ range M.center) ⊆ ((⋃ a, S a) ∪ ⋃ i, walkVertices (R i)) := by
  classical
  have hc (i) : centre i ∈ (R i).support := (hcentre i).1
  have hne₀ (i) : centre i ≠ foot (0, i) := fun he => (hcentre i).2 (Or.inl he)
  have hne₁ (i) : centre i ≠ foot (1, i) := fun he => (hcentre i).2 (Or.inr he)
  let pre (i) := (R i).takeUntil (centre i) (hc i)
  let post (i) := (R i).dropUntil (centre i) (hc i)
  let half (a : LadderVertex) : G.Walk (foot a) (centre a.2) :=
    Fin.cases (motive := fun s => G.Walk (foot (s, a.2)) (centre a.2))
      (pre a.2) (Fin.cases (motive := fun s : Fin 1 => G.Walk (foot (s.succ, a.2)) (centre a.2))
        (post a.2).reverse (fun i => i.elim0)) a.1
  have hp₀ (i) : half (0, i) = pre i := rfl
  have hp₁ (i) : half (1, i) = (post i).reverse := rfl
  have hsubset (a) : walkVertices (half a) ⊆ walkVertices (R a.2) := by
    obtain ⟨s, i⟩ := a
    fin_cases s
    · exact (R i).support_takeUntil_subset_support (hc i)
    · intro v hv
      apply (R i).support_dropUntil_subset_support (hc i)
      change v ∈ walkVertices (half (1, i)) at hv

      rw [hp₁, walkVertices, mem_ofPred_eq, Walk.support_reverse, List.mem_reverse] at hv
      exact hv
  have hhalf (a) : (half a).IsPath := by
    obtain ⟨s, i⟩ := a
    fin_cases s
    · exact (hr i).takeUntil (hc i)
    · exact ((hr i).dropUntil (hc i)).reverse
  have hcn (a) : centre a.2 ≠ foot a := by
    obtain ⟨s, i⟩ := a
    fin_cases s
    · exact hne₀ i
    · exact hne₁ i
  have hn (a) : ¬ (half a).Nil := fun h => (hcn a) h.eq.symm
  let part (a : LadderVertex) : Set V := walkVertices (half a).dropLast
  have haPart (a) : foot a ∈ part a := (half a).dropLast.start_mem_support
  have hPart (a) : part a ⊆ walkVertices (half a) := by
    intro x hx
    change x ∈ (half a).support
    rw [← Walk.support_dropLast_concat (hn a)]
    exact List.mem_append_left _ hx
  have hcPart (a) : centre a.2 ∉ part a := by
    have hn' := (hhalf a).support_nodup
    rw [← Walk.support_dropLast_concat (hn a), ← List.concat_eq_append, List.nodup_concat] at hn'
    exact hn'.1
  have hOther₀ (i) : foot (1, i) ∉ walkVertices (half (0, i)) :=
    Walk.endpoint_notMem_support_takeUntil (hr i) (hc i) (hne₁ i).symm
  have hOther₁ (i) : foot (0, i) ∉ walkVertices (half (1, i)) := by
    rw [hp₁, walkVertices, mem_ofPred_eq, Walk.support_reverse, List.mem_reverse]
    intro h
    exact hne₀ i (split_path_contact (hr i) (hc i) (pre i).start_mem_support h).symm
  have hInter {a} {z : V} (hz : z ∈ part a) (he : z ≠ foot a) : z ∈ walkInterior (R a.2) := by
    refine ⟨hsubset a (hPart a hz), ?_⟩
    obtain ⟨s, i⟩ := a
    fin_cases s
    · rintro (rfl | rfl)
      · exact he rfl
      · exact hOther₀ i (hPart _ hz)
    · rintro (rfl | rfl)
      · exact hOther₁ i (hPart _ hz)
      · exact he rfl
  have hPS {a b : LadderVertex} (hab : a ≠ b) : Disjoint (part a) (S b) := by
    refine Set.disjoint_left.2 fun z hz hs => ?_
    by_cases he : z = foot a
    · exact Set.disjoint_left.1 (hd hab) (he.symm ▸ hfoot a) hs
    · exact Set.disjoint_left.1 (hra a.2 b) (hInter hz he) hs
  have hcross (i) : Disjoint (part (0, i)) (part (1, i)) := by
    refine Set.disjoint_left.2 fun z h₀ h₁ => ?_
    have hl : z ∈ (pre i).support := hPart (0, i) h₀
    have hr' := hPart (1, i) h₁
    rw [hp₁, walkVertices, mem_ofPred_eq, Walk.support_reverse, List.mem_reverse] at hr'
    exact hcPart (0, i) (split_path_contact (hr i) (hc i) hl hr' ▸ h₀)
  have hPP : Pairwise fun a b : LadderVertex => Disjoint (part a) (part b) := by
    rintro ⟨s, i⟩ ⟨t, j⟩ hij
    by_cases he : i = j
    · subst j
      fin_cases s <;> fin_cases t
      · exact (hij rfl).elim
      · exact hcross i
      · exact (hcross i).symm
      · exact (hij rfl).elim
    · exact (hrd he).mono ((hPart (s, i)).trans (hsubset (s, i)))
        ((hPart (t, j)).trans (hsubset (t, j)))
  let bag (a : LadderVertex) := S a ∪ part a
  have hcInj : Function.Injective centre := by
    intro i j he
    by_contra hne
    exact Set.disjoint_left.1 (hrd hne) (hc i) (he.symm ▸ hc j)
  let M : MarkedLadderModel G :=
    { bag := bag
      connected := fun a => induce_union_connected (hS a).preconnected
        (half a).dropLast.connected_induce_support.preconnected ⟨_, hfoot a, haPart a⟩
      disjoint := fun a b hne => ((hd hne).union_right (hPS hne.symm).symm).union_left
        ((hPS hne).union_right (hPP hne))
      center := ⟨centre, hcInj⟩
      center_outside := by
        intro i a h
        rcases h with hs | hp
        · exact Set.disjoint_left.1 (hra i a) (hcentre i) hs
        · by_cases he : i = a.2
          · exact hcPart a (he ▸ hp)
          · exact Set.disjoint_left.1 (hrd he) (hc i) (hsubset a (hPart a hp))
      rim := by
        intro s i
        obtain ⟨u, hu, v, hv, e⟩ := rim s i
        exact ⟨u, Or.inl hu, v, Or.inl hv, e⟩
      spoke := by
        intro s i
        exact ⟨(half (s, i)).penultimate, Or.inr (half (s, i)).dropLast.end_mem_support,
          (half (s, i)).adj_penultimate (hn (s, i))⟩ }
  refine ⟨M, fun _ => rfl, ?_⟩
  intro z hz
  rcases hz with hz | ⟨i, rfl⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hz
    rcases ha with hs | hp
    · exact Or.inl (mem_iUnion.2 ⟨a, hs⟩)
    · exact Or.inr (mem_iUnion.2 ⟨a.2, hsubset a (hPart a hp)⟩)
  · exact Or.inr (mem_iUnion.2 ⟨i, hc i⟩)

end Paper2.HighTangle
