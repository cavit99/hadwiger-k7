module

public import Paper2.ExtTW2022.TightBoundaryLinkage

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

private theorem append_isPath_of_inter_subset {V : Type} {G : SimpleGraph V} {x y z : V}
    {p : G.Walk x y} {q : G.Walk y z} (hp : p.IsPath) (hq : q.IsPath)
    (h : twWalkVertices p ∩ twWalkVertices q ⊆ {y}) : (p.append q).IsPath := by
  refine (p.isPath_append' q).mpr ⟨hp.dropLast, hq, List.disjoint_left.mpr fun v hv hqv => ?_⟩
  have hvP : v ∈ p.support := List.mem_of_mem_dropLast hv
  have he : v = y := h ⟨hvP, hqv⟩
  have hn := hp.support_nodup
  rw [← p.dropLast_support_concat] at hn
  exact (List.nodup_append.mp hn).2.2 _ hv _ (by simp) he

/-- Extend a linkage in the inner graph to the rim along disjoint paths
ending at every boundary vertex. Splicing preserves all inner vertices
of each path and preserves disjointness of the whole family. -/
theorem exists_spliced_boundary_linkage_with_ends {V : Type} {G : SimpleGraph V}
    {U X Rim : Set V} {m : ℕ} {A B : Set U} (P : TWLinkage G Rim X X.ncard)
    (hRange : range P.last = X)
    (hTouch : ∀ i v, v ∈ twWalkVertices (P.path i) → v ∈ U → v = P.last i)
    (Q : TWLinkage (G.induce U) A B m) (hAB : Disjoint A B)
    (hA : Subtype.val '' A ⊆ X) (hB : Subtype.val '' B ⊆ X) :
    ∃ (L : TWLinkage G Rim Rim m) (f g : Fin m → Fin X.ncard),
      ∀ i, P.last (f i) = (Q.first i).val ∧ P.last (g i) = (Q.last i).val ∧
        L.first i = P.first (f i) ∧ L.last i = P.first (g i) ∧
        ((Q.path i).map (⟨Subtype.val, fun h => h⟩ : G.induce U →g G)).IsSubwalk (L.path i) ∧
        twWalkVertices (L.path i) ∩ U = Subtype.val '' twWalkVertices (Q.path i) := by
  classical
  let q (i : Fin m) := (Q.path i).map (⟨Subtype.val, fun h => h⟩ : G.induce U →g G)
  let W (i : Fin m) := twWalkVertices (q i)
  have hW (i : Fin m) : W i = Subtype.val '' twWalkVertices (Q.path i) := by
    ext v
    change v ∈ (q i).support ↔ _
    rw [Walk.support_map, List.mem_map]
    rfl
  have hWSub (i : Fin m) : W i ⊆ U := by
    rw [hW]
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hWDis : Pairwise fun i j => Disjoint (W i) (W j) := by
    intro i j hij
    rw [hW, hW]
    exact Set.disjoint_image_of_injective Subtype.val_injective (Q.disjoint hij)
  have hStart (i : Fin m) : ∃ j, P.last j = (Q.first i).val := by
    change (Q.first i).val ∈ range P.last
    rw [hRange]
    exact hA (mem_image_of_mem _ (Q.first_mem i))
  have hEnd (i : Fin m) : ∃ j, P.last j = (Q.last i).val := by
    change (Q.last i).val ∈ range P.last
    rw [hRange]
    exact hB (mem_image_of_mem _ (Q.last_mem i))
  choose f hf using hStart
  choose g hg using hEnd
  let F (i : Fin m) := (P.path (f i)).copy rfl (hf i)
  let H (i : Fin m) := (P.path (g i)).copy rfl (hg i)
  have hF (i : Fin m) : twWalkVertices (F i) = twWalkVertices (P.path (f i)) := by
    unfold twWalkVertices F
    rw [Walk.support_copy]
  have hH (i : Fin m) : twWalkVertices (H i) = twWalkVertices (P.path (g i)) := by
    unfold twWalkVertices H
    rw [Walk.support_copy]
  have hFH (i : Fin m) : Disjoint (twWalkVertices (F i)) (twWalkVertices (H i)) := by
    rw [hF, hH]
    refine P.disjoint (fun he => ?_)
    have he' : Q.first i = Q.last i := Subtype.ext ((hf i).symm.trans (he ▸ hg i))
    exact Set.disjoint_left.mp hAB (Q.first_mem i) (he'.symm ▸ Q.last_mem i)
  let w (i : Fin m) := ((F i).append (q i)).append (H i).reverse
  have hPath (i : Fin m) : (w i).IsPath := by
    have hp := (Q.isPath i).map (f := (⟨Subtype.val, fun h => h⟩ : G.induce U →g G))
      Subtype.val_injective
    have hFPath : (F i).IsPath := by
      simpa only [Walk.isPath_def, F, Walk.support_copy] using (P.isPath (f i)).support_nodup
    have hHPath : (H i).IsPath := by
      simpa only [Walk.isPath_def, H, Walk.support_copy] using (P.isPath (g i)).support_nodup
    have hQ := append_isPath_of_inter_subset hFPath hp (by
      rintro v ⟨hv, hvQ⟩
      exact (hTouch _ v ((hF i) ▸ hv) (hWSub i hvQ)).trans (hf i))
    refine append_isPath_of_inter_subset hQ hHPath.reverse ?_
    rintro v ⟨hv, hvH⟩
    change v ∈ ((F i).append (q i)).support at hv
    change v ∈ (H i).reverse.support at hvH
    rw [Walk.mem_support_append_iff] at hv
    rw [Walk.support_reverse, List.mem_reverse] at hvH
    rcases hv with hv | hv
    · exact (Set.disjoint_left.mp (hFH i) hv hvH).elim
    · exact (hTouch _ v (hH i ▸ hvH) (hWSub i hv)).trans (hg i)
  have hSupp (i : Fin m) : twWalkVertices (w i) =
      twWalkVertices (F i) ∪ W i ∪ twWalkVertices (H i) := by
    ext v
    change v ∈ (((F i).append (q i)).append (H i).reverse).support ↔ _
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse]
    rfl
  let E (i : Fin m) : Set V := {v | ∃ j, P.last j ∈ W i ∧ v ∈ twWalkVertices (P.path j)}
  have hESub (i : Fin m) : E i ∩ U ⊆ W i := by
    rintro x ⟨⟨j, hj, hx⟩, hxU⟩
    exact (hTouch j x hx hxU).symm ▸ hj
  have hSub (i : Fin m) : twWalkVertices (w i) ⊆ W i ∪ E i := by
    rw [hSupp]
    rintro x ((hx | hx) | hx)
    · exact Or.inr ⟨f i, (hf i).symm ▸ (q i).start_mem_support, hF i ▸ hx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨g i, (hg i).symm ▸ (q i).end_mem_support, hH i ▸ hx⟩
  have hDis : Pairwise fun i j => Disjoint (twWalkVertices (w i)) (twWalkVertices (w j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hD := Set.disjoint_left.mp (hWDis hij)
    rcases hSub i hx with hx | hx <;> rcases hSub j hy with hy | hy
    · exact hD hx hy
    · exact hD hx (hESub j ⟨hy, hWSub i hx⟩)
    · exact hD (hESub i ⟨hx, hWSub j hy⟩) hy
    · obtain ⟨r, hr, hxr⟩ := hx
      obtain ⟨s, hs, hxs⟩ := hy
      have hne : r ≠ s := fun he => hD hr (he.symm ▸ hs)
      exact Set.disjoint_left.mp (P.disjoint hne) hxr hxs
  let L : TWLinkage G Rim Rim m :=
    { first := fun i => P.first (f i)
      last := fun i => P.first (g i)
      path := w
      isPath := hPath
      first_mem := fun i => P.first_mem (f i)
      last_mem := fun i => P.first_mem (g i)
      disjoint := hDis }
  refine ⟨L, f, g, fun i => ⟨hf i, hg i, rfl, rfl, ?_, ?_⟩⟩
  · change (q i).IsSubwalk (w i)
    exact (Walk.isSubwalk_of_append_right (p₁ := F i) rfl).trans
      (Walk.isSubwalk_of_append_left (p₂ := (H i).reverse) rfl)
  · rw [← hW]
    apply Subset.antisymm
    · rintro x ⟨hx, hxU⟩
      exact (hSub i hx).elim id (fun h => hESub i ⟨h, hxU⟩)
    · intro x hx
      exact ⟨hSupp i ▸ Or.inl (Or.inr hx), hWSub i hx⟩

/-- Extend an inner linkage and retain its walks and vertex sets. -/
theorem exists_spliced_boundary_linkage {V : Type} {G : SimpleGraph V}
    {U X Rim : Set V} {m : ℕ} {A B : Set U} (P : TWLinkage G Rim X X.ncard)
    (hRange : range P.last = X)
    (hTouch : ∀ i v, v ∈ twWalkVertices (P.path i) → v ∈ U → v = P.last i)
    (Q : TWLinkage (G.induce U) A B m) (hAB : Disjoint A B)
    (hA : Subtype.val '' A ⊆ X) (hB : Subtype.val '' B ⊆ X) :
    ∃ L : TWLinkage G Rim Rim m,
      ∀ i, ((Q.path i).map (⟨Subtype.val, fun h => h⟩ : G.induce U →g G)).IsSubwalk (L.path i) ∧
        twWalkVertices (L.path i) ∩ U = Subtype.val '' twWalkVertices (Q.path i) := by
  obtain ⟨L, _, _, h⟩ := exists_spliced_boundary_linkage_with_ends P hRange hTouch Q hAB hA hB
  exact ⟨L, fun i => (h i).2.2.2.2⟩

/-- The large-linkage alternative of tightness extends an inner
linkage at the noose to the rim, keeping each inner path intact. -/
theorem exists_rim_linkage_of_inner_linkage {S V : Type} [TopologicalSpace S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) {Δ : Set S}
    (hΔ : IsClosedDisc Δ) (hSub : Δ ⊆ R.rendition.disk) (hVor : R.vortex ⊆ Δ)
    (hBd : discBd Δ ∩ R.support ⊆ R.point '' R.rendition.dec.nodes)
    (L : TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex)
      (R.rendition.dec.boundary Δ).ncard)
    {U : Set V} (hU : U ⊆ R.rendition.dec.discVertices Δ) {A B : Set U} {m : ℕ}
    (Q : TWLinkage (G.induce U) A B m) (hAB : Disjoint A B)
    (hA : Subtype.val '' A ⊆ R.rendition.dec.boundary Δ)
    (hB : Subtype.val '' B ⊆ R.rendition.dec.boundary Δ) :
    ∃ P : TWLinkage G Ω.bar Ω.bar m,
      ∀ i, ((Q.path i).map (⟨Subtype.val, fun h => h⟩ : G.induce U →g G)).IsSubwalk (P.path i) ∧
        twWalkVertices (P.path i) ∩ U = Subtype.val '' twWalkVertices (Q.path i) := by
  obtain ⟨P, hRange, hOutside⟩ := exists_linkage_to_tight_boundary hS R hΔ hSub hVor hBd L
  apply exists_spliced_boundary_linkage P hRange ?_ Q hAB hA hB
  intro i v hv hInside
  by_contra he
  exact hOutside i v hv he (hU hInside)

end Paper2.ExtTW2022
