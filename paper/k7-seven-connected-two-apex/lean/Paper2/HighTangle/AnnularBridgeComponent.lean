module

public import Paper2.HighTangle.BridgeReembedding
import GraphMinor.HP25.RibConnected
import GraphMinor.HP25.SplitTools
import GraphMinor.Surface.TriPath

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.Surface

variable {V : Type} {G : SimpleGraph V}

/-- An edge leaving the bounded side of a drawn cycle ends at a vertex of
that cycle. The endpoints and the cycle remain in the same plane drawing. -/
theorem plane_edge_leaves_cycle_at_vertex {H : SimpleGraph V} {R : Set V}
    (d : PlaneEmbedding H R) {C : List V} (hC : IsCycleList H C)
    (hR : ∀ v ∈ C, v ∈ R) {u v : V} (hu : u ∈ R) (hv : v ∈ R) (e : H.Adj u v)
    (hi : d.pt u ∈ inner (d.cycleImage C)) (ho : d.pt v ∉ inner (d.cycleImage C)) :
    v ∈ C := by
  let F := d.cycleImage C
  let J := isJordanParts (d.isOArc_cycleImage hC hR).some
  by_contra hnv
  have hnu : u ∉ C := fun h => J.inner_subset_compl hi (d.pt_mem_cycleImage hC hR h)
  have hdis : Disjoint (d.line u v) F := by
    apply Set.disjoint_left.2
    intro z hz hzf
    obtain ⟨p, hp, hz'⟩ := mem_iUnion₂.1 hzf
    obtain ⟨h₁, h₂⟩ := List.of_mem_zip hp
    have h₂' := List.mem_rotate.1 h₂
    have e' := hC.2.2 p hp
    have hn : s(u, v) ≠ s(p.1, p.2) := by
      intro h
      rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨h, _⟩
      · exact hnu (h.symm ▸ h₁)
      · exact hnu (h.symm ▸ h₂')
    obtain ⟨w, ⟨hw, hw'⟩, _⟩ := d.inter u hu v hv p.1 (hR _ h₁) p.2 (hR _ h₂') e e' hn ⟨hz, hz'⟩
    have hwC : w ∈ C := hw'.elim (fun h => h.symm ▸ h₁) (fun h => h.symm ▸ h₂')
    exact hw.elim (fun h => hnu (h ▸ hwC)) (fun h => hnv (h ▸ hwC))
  have hcover : d.line u v ⊆ inner F ∪ outer F := by
    rw [J.union_eq]
    exact fun _ hz => Set.disjoint_left.1 hdis hz
  have hline := d.isLine u hu v hv e
  rcases IsPreconnected.subset_or_subset J.isOpen_inner J.isOpen_outer J.disjoint
    hcover hline.isPreconnected_self with h | h
  · exact ho (h hline.right_mem)
  · exact Set.disjoint_left.1 J.disjoint hi (h hline.left_mem)

/-- The external neighbourhood of the drawn vertices inside a cycle is on
that cycle, even in a larger host whose incident edges stay in the drawing. -/
theorem plane_cycle_boundary_guard {H : SimpleGraph V} {R S : Set V}
    (d : PlaneEmbedding H R) {C : List V} (hC : IsCycleList H C) (hR : ∀ v ∈ C, v ∈ R)
    (hEdge : ∀ {u v}, u ∈ R → d.pt u ∈ inner (d.cycleImage C) →
      G.Adj u v → v ∈ R ∧ H.Adj u v) :
    boundary (G.induce S)
      {v | v.val ∈ R ∧ d.pt v.val ∈ inner (d.cycleImage C)} ⊆ {v | v.val ∈ C} := by
  rintro v ⟨hv, u, ⟨hu, hu'⟩, e⟩
  obtain ⟨hvR, e'⟩ := hEdge hu hu' (show G.Adj u.val v.val from e.symm)
  exact plane_edge_leaves_cycle_at_vertex d hC hR hu hvR e' hu' (fun h => hv ⟨hvR, h⟩)

/-- A region and its connected boundary guard lie in one component after
deleting an exterior set. Each path to the deletion set first reaches the
guard while it is still in the vertex-deleted graph. -/
theorem annular_region_in_bridge (hG : G.Preconnected) {I T Z : Set V}
    (hT : (G.induce T).Connected) (hZ : Z.Nonempty)
    (hI : I ⊆ Zᶜ) (hTZ : T ⊆ Zᶜ) (hguard : boundary G I ⊆ T) :
    ∃ D : (delete G Z).ConnectedComponent, I ∪ T ⊆ componentVertices D := by
  let J := delete G Z
  let incl : G.induce T →g J := ⟨fun v => ⟨v.val, hTZ v.2⟩, fun h => h⟩
  obtain ⟨t⟩ := hT.nonempty
  obtain ⟨z, hz⟩ := hZ
  let D := J.connectedComponentMk (incl t)
  have hTc (x : T) : (incl x) ∈ D.supp :=
    (ConnectedComponent.mem_supp_iff _ _).2
      (ConnectedComponent.eq.2 ((hT.preconnected x t).map incl))
  have reaches {u v : V} (P : G.Walk u v) (hu : u ∈ I) (hv : v ∉ I) :
      ∃ x : T, J.Reachable ⟨u, hI hu⟩ (incl x) := by
    induction P with
    | nil => exact (hv hu).elim
    | @cons a b c e P ih =>
      by_cases hb : b ∈ I
      · obtain ⟨x, hx⟩ := ih hb hv
        exact ⟨x, (show J.Adj ⟨a, hI hu⟩ ⟨b, hI hb⟩ from e).reachable.trans hx⟩
      · have hbT : b ∈ T := hguard ⟨hb, a, hu, e.symm⟩
        exact ⟨⟨b, hbT⟩, (show J.Adj ⟨a, hI hu⟩ (incl ⟨b, hbT⟩) from e).reachable⟩
  refine ⟨D, ?_⟩
  rintro v (hv | hv)
  · obtain ⟨P⟩ := hG v z
    obtain ⟨x, hx⟩ := reaches P hv (fun h => hI h hz)
    have hs : J.connectedComponentMk ⟨v, hI hv⟩ = D :=
      (ConnectedComponent.eq.2 hx).trans ((ConnectedComponent.mem_supp_iff _ _).1 (hTc x))
    exact ⟨⟨v, hI hv⟩, (ConnectedComponent.mem_supp_iff _ _).2 hs, rfl⟩
  · exact ⟨incl ⟨v, hv⟩, hTc ⟨v, hv⟩, rfl⟩

/-- A component meeting a region guarded by the deleted vertices stays
inside that region. -/
theorem componentVertices_subset_of_guard {I Z : Set V} {D : (delete G Z).ConnectedComponent}
    (hguard : boundary G I ⊆ Z) (hmeet : (componentVertices D ∩ I).Nonempty) :
    componentVertices D ⊆ I := by
  obtain ⟨x, hx, hxI⟩ := hmeet
  let B := componentVertices D
  have hBZ : B ⊆ Zᶜ := by rintro _ ⟨w, _, rfl⟩; exact w.2
  have stays {u v : B} (P : (G.induce B).Walk u v) (hu : u.val ∈ I) : v.val ∈ I := by
    induction P with
    | nil => exact hu
    | @cons a b c e P ih =>
      apply ih
      by_contra hb
      exact hBZ b.2 (hguard ⟨hb, a.val, hu, e.symm⟩)
  intro y hy
  obtain ⟨P⟩ := (componentVertices_connected D).preconnected ⟨x, hx⟩ ⟨y, hy⟩
  exact stays P hxI

/-- Select the bridge containing the inner rim and the fourth intervening
cycle. The inner deletion and all completion sites lie in this bridge;
its neighbours on the retained outer cycle use untouched vertices. -/
theorem annular_bridge_component (hG : G.Preconnected) {S Z : Set V}
    (hZ : Z.Nonempty) (rim inside ring : Set S) (hr : rim ⊆ inside)
    (hI : Sᶜ ∪ Subtype.val '' inside ⊆ Zᶜ) (hR : Subtype.val '' ring ⊆ Zᶜ)
    (hdisj : Disjoint inside ring)
    (hB : boundary (G.induce S) inside ⊆ ring)
    (hsep : ∀ u ∈ S \ Subtype.val '' rim, ∀ v ∉ S, ¬ G.Adj u v)
    (hconn : ((G.induce S).induce ring).Connected) :
    ∃ D : (delete G Z).ConnectedComponent,
      let B := componentVertices D
      Bᶜ ⊆ S ∧ (∀ {u v}, u ∈ B → v ∉ B → G.Adj u v → u ∈ S) ∧
        inside ∪ ring ⊆ Subtype.val ⁻¹' B ∧
        (Subtype.val ⁻¹' B \ inside : Set S).Nonempty := by
  classical
  let I := Sᶜ ∪ Subtype.val '' inside
  let T := Subtype.val '' ring
  have hT : (G.induce T).Connected := by
    let incl : (G.induce S).induce ring →g G.induce T :=
      ⟨fun v => ⟨v.val.val, v.val, v.2, rfl⟩, fun h => h⟩
    apply hconn.map incl
    rintro ⟨v, w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩
  have hguard : boundary G I ⊆ T := by
    rintro v ⟨hv, u, hu, e⟩
    have hvS : v ∈ S := by
      by_contra h
      exact hv (Or.inl h)
    have hvI : (⟨v, hvS⟩ : S) ∉ inside := fun h => hv (Or.inr ⟨_, h, rfl⟩)
    rcases hu with hu | ⟨u, huI, rfl⟩
    · exact (hsep v ⟨hvS, fun h => hv (Or.inr (image_mono hr h))⟩ u hu e).elim
    · exact ⟨⟨v, hvS⟩, hB ⟨hvI, u, huI, e⟩, rfl⟩
  obtain ⟨D, hD⟩ := annular_region_in_bridge hG hT hZ hI hR hguard
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro v hv
    by_contra h
    exact hv (hD (Or.inl (Or.inl h)))
  · intro u v _ hv e
    by_contra h
    have hvS : v ∈ S := by
      by_contra h'
      exact hv (hD (Or.inl (Or.inl h')))
    have hvr : v ∉ Subtype.val '' rim := fun hp =>
      hv (hD (Or.inl (Or.inr (image_mono hr hp))))
    exact hsep v ⟨hvS, hvr⟩ u h e.symm
  · rintro v (hv | hv)
    · exact hD (Or.inl (Or.inr ⟨v, hv, rfl⟩))
    · exact hD (Or.inr ⟨v, hv, rfl⟩)
  · obtain ⟨v⟩ := hconn.nonempty
    exact ⟨v.val, hD (Or.inr ⟨v.val, v.2, rfl⟩),
      fun hv => Set.disjoint_left.1 hdisj hv v.2⟩

private theorem preconnected_of_positive_connectivity [Finite V] {k : ℕ}
    (hG : IsKConnected k G) (hk : 0 < k) : G.Preconnected := by
  intro u v
  by_contra hn
  let A := {w | G.Reachable u w}
  have h := hG.2 A Aᶜ ⟨u, Reachable.rfl⟩ ⟨v, hn⟩ disjoint_compl_right
    (fun _ hwa _ hwb e => hwb (hwa.trans e.reachable))
  rw [union_compl_self, compl_univ, ncard_empty] at h
  exact (not_le_of_gt hk) h

/-- Choose the bridge in the original disc directly from the fourth
separator and apply the annular cross theorem to that component. -/
theorem annular_cross_of_separating_rings [Finite V] (yu : Yu2003_2_4)
    (hG : IsKConnected 4 G) (hNonplanar : ¬ IsPlanar G)
    {S U R : Set V} {H : SimpleGraph V}
    (d : PlaneEmbedding H R) (hsub : H ≤ G)
    {A : Set ℂ} (hA : IsClosedDisc A) (hd : d.U ⊆ A)
    (L : List V) (hL : IsCycleList H L) (hR : ∀ v ∈ L, v ∈ R)
    (hbd : discBd A = d.cycleImage L)
    (hU : U ⊆ R) (hUL : Disjoint U {v | v ∈ L})
    (hScope : boundary G U ⊆ {v | v ∈ L})
    (hEdge : ∀ {u v}, u ∈ U → G.Adj u v → H.Adj u v)
    (x : Fin 4 ↪ S) (rings rails inside : Fin 4 → Set S) (rim : Set S) (fourth : Fin 4)
    (hxrim : range x ⊆ rim) (hxrail : ∀ i, x i ∈ rails i)
    (hsep : ∀ u ∈ S \ Subtype.val '' rim, ∀ v ∉ S, ¬ G.Adj u v)
    (hRconn : ∀ i, ((G.induce S).induce (rings i)).Connected)
    (hPconn : ∀ i, ((G.induce S).induce (rails i)).Connected)
    (hRdis : Pairwise fun i j => Disjoint (rings i) (rings j))
    (hPdis : Pairwise fun i j => Disjoint (rails i) (rails j))
    (hmet : ∀ i j, (rings i ∩ rails j).Nonempty) (hr : ∀ i, rim ⊆ inside i)
    (hinside : ∀ i, inside i ⊆ inside fourth)
    (hboundary : ∀ i, boundary (G.induce S) (inside i) ⊆ rings i)
    (hC : (G.induce (Subtype.val '' rim)).Connected)
    (hScopeI : Sᶜ ∪ Subtype.val '' (inside fourth) ⊆ U)
    (hScopeR : Subtype.val '' (rings fourth) ⊆ U)
    (hring : Disjoint (inside fourth) (rings fourth)) :
    ∃ (P : (G.induce S).Walk (x 0) (x 2)) (Q : (G.induce S).Walk (x 1) (x 3)),
      P.IsPath ∧ Q.IsPath ∧ Disjoint {v | v ∈ P.support} {v | v ∈ Q.support} := by
  classical
  let Z := {v | v ∈ L}
  have hZ : Z.Nonempty := ⟨L[0]'(by have := hL.1; omega), List.getElem_mem _⟩
  have hUZ : U ⊆ Zᶜ := fun _ hu hz => Set.disjoint_left.1 hUL hu hz
  obtain ⟨D, hOutside, hCollar, hInner, hsurvive⟩ := annular_bridge_component
    (preconnected_of_positive_connectivity hG (by decide)) hZ rim (inside fourth) (rings fourth)
    (hr fourth) (hScopeI.trans hUZ) (hScopeR.trans hUZ) hring (hboundary fourth) hsep (hRconn fourth)
  let B := componentVertices D
  obtain ⟨w⟩ := (hRconn fourth).nonempty
  have hBU : B ⊆ U := componentVertices_subset_of_guard hScope
    ⟨w.val.val, hInner (Or.inr w.2), hScopeR ⟨w.val, w.2, rfl⟩⟩
  have hBoundary : boundary G B ⊆ Z := componentVertices_boundary_subset D
  have hBR : B ∪ boundary G B ⊆ R :=
    union_subset (hBU.trans hU) (hBoundary.trans (fun _ h => hR _ h))
  have hBZ : B ⊆ Zᶜ := by rintro _ ⟨y, _, rfl⟩; exact y.2
  let C : List ↥Bᶜ := L.pmap (fun v hv => ⟨v, hv⟩)
    (fun _ hv hb => hBZ hb hv)
  have hCL : C.map Subtype.val = L := by
    simp only [C, List.map_pmap, List.pmap_eq_map]
    exact congrFun List.map_id_fun' L
  have hCycle : IsCycleList (G.induce Bᶜ) C := by
    refine ⟨?_, List.Nodup.of_map Subtype.val (hCL.symm ▸ hL.2.1), ?_⟩
    · simpa only [← hCL, List.length_map] using hL.1
    · intro p hp
      apply hsub
      change H.Adj p.1.val p.2.val
      have h₀ : (p.1.val, p.2.val) ∈ L.zip (L.rotate 1) := by
        rw [← hCL, ← List.map_rotate, List.zip_map]
        exact List.mem_map_of_mem hp
      exact hL.2.2 _ h₀
  apply annular_cross_of_disc_bridge yu hG hNonplanar d hA hd hBR ?_
    C hCycle (hCL.symm ▸ hL) ?_ ?_ ?_ x rings rails inside rim fourth hxrim hxrail hsep
    hRconn hPconn hRdis hPdis hmet hr hinside hboundary (componentVertices_connected D)
    hC hOutside hCollar hInner hsurvive
  · intro u v e h
    exact h.elim (fun hu => hEdge (hBU hu) e) (fun hv => (hEdge (hBU hv) e.symm).symm)
  · simpa only [hCL] using hR
  · simpa only [hCL] using hbd
  · intro v hv
    rw [hCL]
    exact hBoundary hv

end Paper2.HighTangle
