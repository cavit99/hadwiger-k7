module

public import Paper2.ExtMader.CriticalStructure

@[expose] public section

namespace Paper2.ExtMader

open SimpleGraph Set

variable {V : Type} [Finite V] {G : SimpleGraph V}

private theorem no_clique_boundary (critical : MinorMinimalNonSixColourable G)
    {A B : Set V} (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : ¬ G.IsClique (A ∪ B)ᶜ := by
  have hne (S : Set V) (hs : S.Nonempty) : Sᶜ ≠ univ := by
    obtain ⟨s, hs⟩ := hs
    exact fun h => (show s ∈ Sᶜ from h.symm ▸ mem_univ s) hs
  rw [compl_union, inter_comm]
  apply critical_no_clique_separator critical (hne B hb) (hne A ha)
  · rw [← compl_inter, disjoint_iff_inter_eq_empty.1 hd.symm, compl_empty]
  · intro a ha b hb
    exact hsep a (not_not.mp ha) b (not_not.mp hb)

/-- A component in either shore of a minimum separation meets every boundary
vertex by an edge. Consequently any prescribed subset of the boundary can be
attached to that component. -/
private theorem connected_shore_bundle {A B : Set V} (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : Disjoint A B) (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (hmin : IsKConnected ((A ∪ B)ᶜ.ncard) G) {U : Set V} (hU : U ⊆ (A ∪ B)ᶜ) :
    ∃ C ⊆ A, C.Nonempty ∧ (G.induce (C ∪ U)).Connected := by
  classical
  obtain ⟨a, ha⟩ := ha
  let P := (G.induce A).connectedComponentMk ⟨a, ha⟩
  let C : Set V := Subtype.val '' P.supp
  have hCA : C ⊆ A := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have haC : a ∈ C := ⟨⟨a, ha⟩, rfl, rfl⟩
  have hclosed {x y : V} (hx : x ∈ C) (hy : y ∈ A) (hxy : G.Adj x y) : y ∈ C := by
    obtain ⟨x, hx, rfl⟩ := hx
    have h' : (G.induce A).Adj x ⟨y, hy⟩ := hxy
    exact ⟨⟨y, hy⟩, (P.mem_supp_congr_adj h').1 hx, rfl⟩
  have hedge (s : V) (hs : s ∈ (A ∪ B)ᶜ) : ∃ x ∈ C, G.Adj x s := by
    by_contra! h
    let Y := (A \ C) ∪ B ∪ {s}
    have hCY : Disjoint C Y := by
      rw [Set.disjoint_left]
      rintro x hx ((⟨_, hax⟩ | hbx) | rfl)
      · exact hax hx
      · exact Set.disjoint_left.1 hd (hCA hx) hbx
      · exact hs (Or.inl (hCA hx))
    have hn := hmin.2 C Y ⟨a, haC⟩ (hb.mono (fun _ h => Or.inl (Or.inr h))) hCY (by
      rintro x hx y ((⟨hay, hcy⟩ | hby) | rfl) hxy
      · exact hcy (hclosed hx hay hxy)
      · exact hsep x (hCA hx) y hby hxy
      · exact h x hx hxy)
    have hY : (C ∪ Y)ᶜ = (A ∪ B)ᶜ \ {s} := by
      ext x
      have hx : x ∈ C → x ∈ A := fun h => hCA h
      simp only [Y, mem_compl_iff, mem_union, mem_sdiff, mem_singleton_iff]
      tauto
    rw [hY] at hn
    exact (Set.ncard_sdiff_singleton_lt_of_mem hs).not_ge hn
  have hConn : (G.induce C).Connected := by
    let f (x : P.supp) : C := ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
    have hf : Function.Surjective f := by
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    exact P.connected_toSimpleGraph.map ⟨f, fun h => h⟩ hf
  refine ⟨C, hCA, ⟨a, haC⟩, (SimpleGraph.connected_iff_exists_forall_reachable _).2 ?_⟩
  let g : G.induce C →g G.induce (C ∪ U) := (G.induceHomOfLE Set.subset_union_left).toHom
  refine ⟨g ⟨a, haC⟩, ?_⟩
  rintro ⟨x, hx | hx⟩
  · exact (hConn ⟨a, haC⟩ ⟨x, hx⟩).map g
  · obtain ⟨w, hw, hax⟩ := hedge x (hU hx)
    exact ((hConn ⟨a, haC⟩ ⟨w, hw⟩).map g).trans
      (show (G.induce (C ∪ U)).Adj (g ⟨w, hw⟩) ⟨x, Or.inr hx⟩ from hax).reachable

/-- No minimum separator of a contraction-critical graph is independent. -/
theorem critical_no_independent_minimum_boundary (critical : MinorMinimalNonSixColourable G)
    {A B : Set V} (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (hmin : IsKConnected ((A ∪ B)ᶜ.ncard) G) (hS : ((A ∪ B)ᶜ).Nonempty) :
    ¬ G.IsIndepSet (A ∪ B)ᶜ := by
  let S : Set V := (A ∪ B)ᶜ
  intro hi
  obtain ⟨s, hs⟩ := hS
  have colour (X Y : Set V) (hx : X.Nonempty) (hy : Y.Nonempty) (hd : Disjoint X Y)
      (hsep : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) (he : (X ∪ Y)ᶜ = S) :
      ∃ c : (G.induce Xᶜ).Coloring (Fin 6), ∀ x y : ↥Xᶜ, x.1 ∈ S → y.1 ∈ S → c x = c y := by
    obtain ⟨C, hCX, ⟨r, hr⟩, hconn⟩ := connected_shore_bundle hx hy hd hsep
      (he.symm ▸ hmin) (U := S) he.symm.subset
    have hSx : S ⊆ Xᶜ := by intro x hx h; exact (he.symm ▸ hx) (Or.inl h)
    have eq : Xᶜ ∩ (C ∪ S) = S := by
      ext x
      constructor
      · rintro ⟨hn, hc | hs⟩
        · exact (hn (hCX hc)).elim
        · exact hs
      · exact fun hx => ⟨hSx hx, Or.inr hx⟩
    obtain ⟨c, hc⟩ := sixColourable_after_collapse critical (D := C ∪ S) (U := Xᶜ)
      (Or.inl hr) (Or.inr hs) (fun h => hSx hs (h.symm ▸ hCX hr)) hconn (eq.symm ▸ hi)
    exact ⟨c, fun x y hx hy => hc x y (Or.inr hx) (Or.inr hy)⟩
  obtain ⟨cx, hcx⟩ := colour A B ha hb hd hsep rfl
  obtain ⟨cy, hcy⟩ := colour B A hb ha hd.symm (fun b hb a ha h => hsep a ha b hb h.symm)
    (by rw [union_comm])
  apply critical.1 (colour_of_matching_partitions (X := Aᶜ) (Y := Bᶜ) ?_ ?_ cx cy ?_)
  · rw [← compl_inter, disjoint_iff_inter_eq_empty.1 hd, compl_empty]
  · intro a ha b hb h
    exact hsep b (not_not.mp hb) a (not_not.mp ha) h.symm
  · intro a b
    have hs₁ : a.1 ∈ S := fun h => h.elim a.2.1 a.2.2
    have hs₂ : b.1 ∈ S := fun h => h.elim b.2.1 b.2.2
    exact iff_of_true (hcx _ _ hs₁ hs₂) (hcy _ _ hs₁ hs₂)

/-- The order and clique-separator arguments give two-connectivity. -/
theorem critical_twoConnected (critical : MinorMinimalNonSixColourable G)
    (horder : 2 < order V) : IsKConnected 2 G := by
  refine ⟨horder, ?_⟩
  intro A B ha hb hd hsep
  by_contra! h
  refine no_clique_boundary critical ha hb hd hsep ?_
  intro a ha b hb hab
  have hsub : ({a, b} : Set V) ⊆ (A ∪ B)ᶜ := by rintro _ (rfl | rfl) <;> assumption
  have hn := Set.ncard_le_ncard hsub
  rw [Set.ncard_pair hab] at hn
  omega

/-- At order two, a boundary is a clique or an independent set. -/
theorem critical_threeConnected (critical : MinorMinimalNonSixColourable G)
    (horder : 3 < order V) : IsKConnected 3 G := by
  have ht := critical_twoConnected critical (by omega)
  refine ⟨horder, ?_⟩
  intro A B ha hb hd hsep
  by_contra! h
  have he : (A ∪ B)ᶜ.ncard = 2 := by have := ht.2 A B ha hb hd hsep; omega
  have hmin : IsKConnected (A ∪ B)ᶜ.ncard G := he.symm ▸ ht
  have hn := no_clique_boundary critical ha hb hd hsep
  rw [SimpleGraph.IsClique, Set.Pairwise] at hn
  push Not at hn
  obtain ⟨a, ha', b, hb', hab, hno⟩ := hn
  have hsub : ({a,b} : Set V) ⊆ (A ∪ B)ᶜ := by rintro _ (rfl | rfl) <;> assumption
  have hEq := Set.eq_of_subset_of_ncard_le hsub (by rw [he, Set.ncard_pair hab])
  apply critical_no_independent_minimum_boundary critical ha hb hd hsep hmin ⟨a, ha'⟩
  rw [← hEq]
  rintro x (rfl | rfl) y (rfl | rfl) hxy h
  · exact hxy rfl
  · exact hno h
  · exact hno h.symm
  · exact hxy rfl

end Paper2.ExtMader
