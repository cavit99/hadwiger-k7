module

public import GraphMinor.GM07.JoinDiscs
import GraphMinor.GM14.DiscSlope
import GraphMinor.GM16.FiniteLineDrawing
import GraphMinor.Surface.SurfaceGraph

@[expose] public section

namespace Paper2.HighTangle

open Set GraphMinor Surface

variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- Enlarge a disc along pairwise disjoint arcs, keeping their remote ends
on the new boundary and avoiding the rest of the protected closed set. -/
theorem tapered_disc_along_tails {ι : Type} [Finite ι] (hS : IsClosedSurface S)
    {A Z : Set S} (hA : IsClosedDisc A) (hZ : IsClosed Z) (hAZ : Disjoint A Z)
    (L : ι → Set S) (p b : ι → S) (hL : ∀ i, IsLineWithEnds (L i) (p i) (b i))
    (hp : ∀ i, p i ∈ discBd A) (hb : ∀ i, b i ∈ Z)
    (hLA : ∀ i, L i ∩ A = {p i}) (hLZ : ∀ i, L i ∩ Z ⊆ {b i})
    (hdis : Pairwise fun i j => Disjoint (L i) (L j)) :
    ∃ D, IsClosedDisc D ∧ A ⊆ D ∧ (∀ i, L i ⊆ D) ∧
      D ∩ Z = range b ∧ discBd D ∩ Z = range b := by
  classical
  let _ := Fintype.ofFinite ι
  have hbp (i : ι) : b i ≠ p i := fun h => Set.disjoint_left.1 hAZ
    (h.symm ▸ Surface.discBd_subset A (hp i)) (hb i)
  have grows (s : Finset ι) : ∃ D, IsClosedDisc D ∧ A ⊆ D ∧
      (∀ i ∈ s, L i ⊆ D) ∧ D ∩ Z ⊆ b '' (s : Set ι) ∧
      (∀ i ∈ s, b i ∈ discBd D) ∧
      ∀ i ∉ s, L i ∩ D = {p i} ∧ p i ∈ discBd D := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨A, hA, Subset.rfl, by simp, ?_, by simp, fun i _ => ⟨hLA i, hp i⟩⟩
      exact fun _ h => (Set.disjoint_left.1 hAZ h.1 h.2).elim
    | @insert i s his ih =>
      obtain ⟨D, hD, hAD, hdone, hDZ, hbd, hrest⟩ := ih
      let Y := Z ∪ ⋃ j ∈ {j : ι | j ∉ insert i s}, L j
      have hY : IsClosed Y := hZ.union ((Set.toFinite _).isClosed_biUnion
        fun j _ => (hL j).isCompact.isClosed)
      have unprocessed {j : ι} (hj : j ∉ insert i s) : L j ⊆ Y :=
        fun _ h => Or.inr (mem_iUnion₂.2 ⟨j, hj, h⟩)
      have hYl : L i ∩ Y ⊆ {b i} := by
        rintro z ⟨hz, hzZ | h⟩
        · exact hLZ i ⟨hz, hzZ⟩
        · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 h
          have hij : i ≠ j := fun he => hj (he ▸ Finset.mem_insert_self i s)
          exact (Set.disjoint_left.1 (hdis hij) hz hzj).elim
      have hpY : p i ∉ Y := fun h => (hbp i)
        (show p i = b i from hYl ⟨(hL i).left_mem, h⟩).symm
      have hbD : b i ∉ D := fun h => hbp i (by
        have hh : b i ∈ L i ∩ D := ⟨(hL i).right_mem, h⟩
        rwa [(hrest i his).1] at hh)
      have hLavoid : L i ∩ (D ∪ Y) ⊆ {p i, b i} := by
        rintro z ⟨hz, hzD | hzY⟩
        · have h : z ∈ L i ∩ D := ⟨hz, hzD⟩
          rw [(hrest i his).1] at h
          exact Or.inl h
        · exact Or.inr (hYl ⟨hz, hzY⟩)
      obtain ⟨K, _, _, hK, hLK, hKguard, hpk, hbk, _⟩ :=
        exists_edge_lens hS (hL i) (hbp i).symm (hD.isClosed.union hY) hLavoid
      have hDK : D ∩ K = {p i} := by
        ext z
        constructor
        · intro hz
          rcases hKguard ⟨hz.2, Or.inl hz.1⟩ with h | h
          · exact h
          · exact (hbD (h ▸ hz.1)).elim
        · rintro rfl
          exact ⟨Surface.discBd_subset D (hrest i his).2, Surface.discBd_subset K hpk⟩
      obtain ⟨E, hE, hDE, hED, _, hkeep, _⟩ :=
        GraphMinor.GM07.exists_join hS hD hK hDK (hrest i his).2 hpk hY.isOpen_compl hpY
      have hEY {z : S} (hz : z ∈ E) (hy : z ∈ Y) : z ∈ D ∨ z = b i := by
        rcases hED hz with (hzD | hzK) | h
        · exact Or.inl hzD
        · rcases hKguard ⟨hzK, Or.inr hy⟩ with h | h
          · exact (hpY (h ▸ hy)).elim
          · exact Or.inr h
        · exact (h hy).elim
      have keep {z : S} (hz : z ∈ discBd D ∪ discBd K) (hy : z ∈ Y) : z ∈ discBd E :=
        hkeep ⟨hz, not_not.mpr hy⟩
      refine ⟨E, hE, hAD.trans (subset_union_left.trans hDE), ?_, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hLK.trans (subset_union_right.trans hDE)
        · exact (hdone j hj).trans (subset_union_left.trans hDE)
      · rintro z ⟨hz, hzZ⟩
        rcases hEY hz (Or.inl hzZ) with hzD | rfl
        · exact image_mono (show (s : Set ι) ⊆ ↑(insert i s) from
            fun j hj => Finset.mem_insert_of_mem hj) (hDZ ⟨hzD, hzZ⟩)
        · exact ⟨i, Finset.mem_insert_self i s, rfl⟩
      · intro j hj
        rcases Finset.mem_insert.1 hj with he | hj
        · subst j
          exact keep (Or.inr hbk) (Or.inl (hb i))
        · exact keep (Or.inl (hbd j hj)) (Or.inl (hb j))
      · intro j hj
        have hjs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
        have hpj : p j ∈ L j := (hL j).left_mem
        refine ⟨?_, keep (Or.inl (hrest j hjs).2) (unprocessed hj hpj)⟩
        ext z
        constructor
        · rintro ⟨hzL, hzE⟩
          rcases hEY hzE (unprocessed hj hzL) with hzD | rfl
          · exact (hrest j hjs).1 ▸ ⟨hzL, hzD⟩
          · have hji : j ≠ i := fun he => hj (he.symm ▸ Finset.mem_insert_self i s)
            exact (Set.disjoint_left.1 (hdis hji) hzL (hL i).right_mem).elim
        · rintro rfl
          exact ⟨hpj, hDE (Or.inl (Surface.discBd_subset D (hrest j hjs).2))⟩
  obtain ⟨D, hD, hAD, hdone, hDZ, hbd, _⟩ := grows Finset.univ
  have hrange : range b ⊆ discBd D ∩ Z := by
    rintro _ ⟨i, rfl⟩
    exact ⟨hbd i (Finset.mem_univ i), hb i⟩
  have hs : D ∩ Z ⊆ range b := hDZ.trans (image_subset_range _ _)
  have hbD : discBd D ∩ Z ⊆ D ∩ Z := inter_subset_inter_left _ (Surface.discBd_subset D)
  exact ⟨D, hD, hAD, fun i => hdone i (Finset.mem_univ i),
    hs.antisymm (hrange.trans hbD), (hbD.trans hs).antisymm hrange⟩

/-- Thicken a star to a disc meeting the retained closed set precisely at
the marked ends of the spokes, all on its boundary. -/
theorem tapered_disc_around_star {ι : Type} [Finite ι] (hS : IsClosedSurface S)
    {Z : Set S} (hZ : IsClosed Z) {a : S} (ha : a ∉ Z)
    (L : ι → Set S) (b : ι → S) (hL : ∀ i, IsLineWithEnds (L i) a (b i))
    (hb : ∀ i, b i ∈ Z) (hLZ : ∀ i, L i ∩ Z ⊆ {b i})
    (hdis : Pairwise fun i j => L i ∩ L j ⊆ ({a} : Set S)) :
    ∃ D, IsClosedDisc D ∧ a ∈ discInt D ∧ (∀ i, L i ⊆ D) ∧
      D ∩ Z = range b ∧ discBd D ∩ Z = range b := by
  classical
  let P := insert a (range b)
  have haP : a ∈ P := mem_insert _ _
  have hbP (i : ι) : b i ∈ P := Or.inr (mem_range_self i)
  have hab (i : ι) : a ≠ b i := fun h => ha (h.symm ▸ hb i)
  have hLP (i : ι) : L i ∩ P = {a, b i} := by
    ext y
    constructor
    · rintro ⟨hy, hyP⟩
      rcases hyP with rfl | ⟨j, rfl⟩
      · exact Or.inl rfl
      · by_cases hij : i = j
        · exact Or.inr (congrArg b hij.symm)
        · exact Or.inl (hdis hij ⟨hy, (hL j).right_mem⟩)
    · rintro (rfl | rfl)
      · exact ⟨(hL i).left_mem, haP⟩
      · exact ⟨(hL i).right_mem, hbP i⟩
  obtain ⟨Γ, hΓU, hΓV, _⟩ := GraphMinor.GM16.exists_drawing_of_finite_lines
    (I := univ) (Set.toFinite _) (Set.toFinite P) (fun _ => a) b L
    (fun i _ => hL i) (fun i _ => hab i) (fun i _ => hLP i)
    (fun _ _ _ _ hij _ h => Or.inl (hdis hij h))
  obtain ⟨A, hA, hAZ⟩ := GraphMinor.GM07.exists_starDisc hS Γ
    (hΓV.symm ▸ haP) hZ.isOpen_compl ha
  have exits (i : ι) : ∃ (p : S) (L' : Set S),
      IsLineWithEnds L' p (b i) ∧ L' ∪ (L i ∩ A) = L i ∧
      L' ∩ A = {p} ∧ p ∈ discBd A ∧ a ∉ L' := by
    let Y := P ∪ ⋃ j ∈ {j : ι | j ≠ i}, L j
    have hY : IsClosed Y := (Set.toFinite P).isClosed.union
      ((Set.toFinite _).isClosed_biUnion fun j _ => (hL j).isCompact.isClosed)
    have hcover : Γ.U ⊆ L i ∪ Y := by
      intro z hz
      rw [hΓU] at hz
      rcases hz with hP | hz
      · exact Or.inr (Or.inl hP)
      · obtain ⟨j, _, h⟩ := mem_iUnion₂.1 hz
        by_cases hji : j = i
        · exact Or.inl (hji ▸ h)
        · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨j, hji, h⟩))
    have hLΓ : L i ⊆ Γ.U := fun z hz =>
      hΓU.symm ▸ Or.inr (mem_iUnion₂.2 ⟨i, mem_univ _, hz⟩)
    have hmeet : L i ∩ Y ⊆ Γ.V := by
      rintro z ⟨hz, hzP | h⟩
      · exact hΓV.symm ▸ hzP
      · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 h
        exact hΓV.symm ▸ (show z ∈ P from Or.inl (hdis (Ne.symm hj) ⟨hz, hzj⟩))
    have hLc := (hL i).isCompact.isClosed
    have hNice := GraphMinor.GM07.nice_of_cover hLc hY hcover hLΓ hmeet
    obtain ⟨p, P', Q', hp', _, hun, hcut, hQ, hpa, _, _⟩ :=
      GraphMinor.GM07.exists_ray hS hA (hL i).symm (fun h => hAZ h (hb i)) hLc hNice
        (union_empty (L i)).symm isClosed_empty (by simp)
    have hPA : P' ∩ A = {p} := by
      ext z
      constructor
      · rintro ⟨hzP', hzA⟩
        exact hcut ▸ ⟨hzP', hQ.symm ▸ ⟨hun ▸ Or.inl hzP', hzA⟩⟩
      · rintro rfl
        exact ⟨hp'.right_mem, Surface.discBd_subset A hpa⟩
    refine ⟨p, P', hp'.symm, hQ ▸ hun, hPA, hpa, fun hap' => hA.mem.2 ?_⟩
    have hh : a ∈ P' ∩ A := ⟨hap', hA.mem.1⟩
    have hap : a = p := by rwa [hPA] at hh
    exact hap.symm ▸ hpa
  choose p L' hL' hsplit hL'A hp haL' using exits
  have hsub (i : ι) : L' i ⊆ L i := (hsplit i) ▸ subset_union_left
  have hdis' : Pairwise fun i j => Disjoint (L' i) (L' j) := by
    intro i j hij
    refine Set.disjoint_left.2 fun z hzi hzj => haL' i ?_
    have hz : z = a := hdis hij ⟨hsub i hzi, hsub j hzj⟩
    exact hz ▸ hzi
  obtain ⟨D, hD, hAD, hL'D, hDZ, hbd⟩ := tapered_disc_along_tails hS hA.disc hZ
    (Set.disjoint_left.2 fun _ hx hz => hAZ hx hz) L' p b hL' hp hb hL'A
    (fun i _ h => hLZ i ⟨hsub i h.1, h.2⟩) hdis'
  have hai : a ∈ discInt D := Surface.discInt_mono
    (fun x => (hS.2.2 x).isManifoldPoint) hA.disc hAD hA.mem
  exact ⟨D, hD, hai, fun i => (hsplit i) ▸ union_subset (hL'D i) (inter_subset_right.trans hAD),
    hDZ, hbd⟩

/-- When the spokes are proper arcs from the hub to the boundary of a
disc, the tapered disc lies on that side of the boundary. -/
theorem tapered_disc_in_star_side {ι : Type} [Finite ι] (hS : IsClosedSurface S)
    {Z E : Set S} (hZ : IsClosed Z) (hE : IsClosedDisc E)
    {a : S} (haZ : a ∉ Z) (haE : a ∈ interior E)
    (L : ι → Set S) (b : ι → S) (hL : ∀ i, IsLineWithEnds (L i) a (b i))
    (hbZ : ∀ i, b i ∈ Z) (hbE : ∀ i, b i ∈ discBd E)
    (hLZ : ∀ i, L i ∩ Z ⊆ {b i}) (hLE : ∀ i, L i \ {b i} ⊆ interior E)
    (hdis : Pairwise fun i j => L i ∩ L j ⊆ ({a} : Set S)) :
    ∃ D, IsClosedDisc D ∧ a ∈ discInt D ∧ D ⊆ E ∧
      D ∩ Z = range b ∧ discBd D ∩ discBd E = range b := by
  let Z' := Z ∪ (interior E)ᶜ
  have hZ' : IsClosed Z' := hZ.union isOpen_interior.isClosed_compl
  have hLZ' (i : ι) : L i ∩ Z' ⊆ {b i} := by
    rintro z ⟨hz, h | h⟩
    · exact hLZ i ⟨hz, h⟩
    · by_contra hne
      exact h (hLE i ⟨hz, hne⟩)
  obtain ⟨D, hD, haD, _, hDZ, hbd⟩ := tapered_disc_around_star hS hZ'
    (show a ∉ Z' from fun h => h.elim haZ (fun ha => ha haE)) L b hL
    (fun i => Or.inl (hbZ i)) hLZ' hdis
  have hDE : D ⊆ E := by
    intro z hz
    by_cases h : z ∈ interior E
    · exact interior_subset h
    · obtain ⟨i, rfl⟩ : z ∈ range b := hDZ ▸ ⟨hz, Or.inr h⟩
      exact Surface.discBd_subset E (hbE i)
  have hmarks : range b ⊆ discBd D := fun z hz => (hbd.symm ▸ hz : z ∈ discBd D ∩ Z').1
  refine ⟨D, hD, haD, hDE, ?_, ?_⟩
  · apply Subset.antisymm
    · intro z h
      exact hDZ ▸ (show z ∈ D ∩ Z' from ⟨h.1, Or.inl h.2⟩)
    · rintro _ ⟨i, rfl⟩
      exact ⟨Surface.discBd_subset D (hmarks (mem_range_self i)), hbZ i⟩
  · apply Subset.antisymm
    · rintro z ⟨h₁, h₂⟩
      have hout : z ∉ interior E := ((GM14.IsClosedDisc.frontier_eq_discBd hS hE).symm ▸ h₂).2
      exact hbd ▸ ⟨h₁, Or.inr hout⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨hmarks (mem_range_self i), hbE i⟩

end Paper2.HighTangle
