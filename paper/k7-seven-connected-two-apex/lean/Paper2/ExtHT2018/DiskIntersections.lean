module

public import Paper2.ExtHT2018.DiskProjection

/-! Distinct lifted disks meet only at a vertex or along an edge. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U}

/-- Two distinct disks with two common vertices share the edge between
them and have no other common vertices. -/
def DiskIntersections (D : Disks F) : Prop :=
  D.Pairwise fun C E => ∀ ⦃x y⦄, x ≠ y → x ∈ C.verts ∩ E.verts → y ∈ C.verts ∩ E.verts →
    C.Adj x y ∧ E.Adj x y ∧ ∀ z ∈ C.verts ∩ E.verts, z = x ∨ z = y

private theorem same_split_fibre {v : U} {x y : Option U}
    (h : x.getD v = y.getD v) (hne : x ≠ y) :
    (x = none ∧ y = some v) ∨ (x = some v ∧ y = none) := by
  cases x <;> cases y
  · exact (hne rfl).elim
  · exact Or.inl ⟨rfl,congrArg some h.symm⟩
  · exact Or.inr ⟨congrArg some h,rfl⟩
  · exact (hne (congrArg some h)).elim

theorem Split.diskIntersections_of_conforming {D : Disks F} (hD : DiskIntersections D)
    {v : U} (S : Split F v) (hS : S.Conforming D) : DiskIntersections (S.disks D) := by
  rintro _ ⟨C,hC,rfl⟩ _ ⟨E,hE,rfl⟩ hCE x y hxy hx hy
  have hne : C ≠ E := fun h => hCE (congrArg S.lift h)
  let common := (S.lift C).verts ∩ (S.lift E).verts
  have hmem {z : Option U} (hz : z ∈ common) : z.getD v ∈ C.verts ∩ E.verts :=
    ⟨S.lift_project_mem C hz.1,S.lift_project_mem E hz.2⟩
  have sole {s t : Option U} (hs : s ∈ common) (ht : t ∈ common)
      (he : s.getD v = t.getD v) (hne' : s ≠ t) :
      S.Crosses C ∧ S.Crosses E ∧ C.verts ∩ E.verts = {v} := by
    have pair : none ∈ common ∧ some v ∈ common := by
      rcases same_split_fibre he hne' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨hs,ht⟩
      · exact ⟨ht,hs⟩
    have hCc := S.crosses_of_both_lift_vertices C pair.1.1 pair.2.1
    have hEc := S.crosses_of_both_lift_vertices E pair.1.2 pair.2.2
    exact ⟨hCc,hEc,hS.crossing_intersection hC hE hCc hEc hne⟩
  by_cases he : x.getD v = y.getD v
  · obtain ⟨hCc,hEc,hinter⟩ := sole hx hy he hxy
    have he₁ := (S.lift_first_mate C).mpr hCc
    have he₂ := (S.lift_first_mate E).mpr hEc
    have hAll (z : Option U) (hz : z ∈ common) : z = none ∨ z = some v := by
      have hz' : z.getD v ∈ ({v} : Set U) := hinter ▸ hmem hz
      cases z with
      | none => exact Or.inl rfl
      | some z => exact Or.inr (congrArg some hz')
    rcases same_split_fibre he hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨he₁.symm,he₂.symm,hAll⟩
    · exact ⟨he₁,he₂,fun z hz => (hAll z hz).symm⟩
  · obtain ⟨hCx,hEx,honly⟩ := hD hC hE hne he (hmem hx) (hmem hy)
    have uniq {u w : Option U} (hu : u ∈ common) (hw : w ∈ common)
        (h : u.getD v = w.getD v) : u = w := by
      by_contra hn
      have hinter := (sole hu hw h hn).2.2
      have hx' : x.getD v ∈ ({v} : Set U) := hinter ▸ hmem hx
      have hy' : y.getD v ∈ ({v} : Set U) := hinter ▸ hmem hy
      exact he (hx'.trans hy'.symm)
    have heC := S.lift_adj_of_adj C hCx
    have heE := S.lift_adj_of_adj E hEx
    have hx' : S.endpoint (x.getD v) (y.getD v) = x :=
      uniq ⟨heC.fst_mem,heE.fst_mem⟩ hx (ExpansionProjection.projected_endpoint S _ _)
    have hy' : S.endpoint (y.getD v) (x.getD v) = y :=
      uniq ⟨heC.snd_mem,heE.snd_mem⟩ hy (ExpansionProjection.projected_endpoint S _ _)
    rw [hx',hy'] at heC heE
    exact ⟨heC,heE,fun z hz => (honly _ (hmem hz)).imp (uniq hz hx) (uniq hz hy)⟩

theorem triangular_diskIntersections [Finite U] : DiskIntersections (TriangularDisks F) := by
  intro C hC E hE hne x y hxy hx hy
  have hc : C.Adj x y := by
    rw [hC.1]
    exact ⟨hx.1,hy.1,hC.2.2 hx.1 hy.1 hxy⟩
  have he : E.Adj x y := by
    rw [hE.1]
    exact ⟨hx.2,hy.2,hE.2.2 hx.2 hy.2 hxy⟩
  refine ⟨hc,he,fun z hz => ?_⟩
  by_contra! hn
  have hsubsetC : ({x,y,z} : Set U) ⊆ C.verts :=
    insert_subset hx.1 (insert_subset hy.1 (singleton_subset_iff.mpr hz.1))
  have hsubsetE : ({x,y,z} : Set U) ⊆ E.verts :=
    insert_subset hx.2 (insert_subset hy.2 (singleton_subset_iff.mpr hz.2))
  have hcard : ({x,y,z} : Set U).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxy,hn.1.symm]),Set.ncard_pair hn.2.symm]
  have hc' := Set.eq_of_subset_of_ncard_le hsubsetC (by rw [hcard,hC.2.1])
  have he' := Set.eq_of_subset_of_ncard_le hsubsetE (by rw [hcard,hE.2.1])
  exact hne (hC.1.trans ((congrArg (inducedSubgraph F) (hc'.symm.trans he')).trans hE.1.symm))

/-- The disk intersection condition holds after every conforming split. -/
theorem diskIntersections_of_expansion {A B : GraphWithDisks}
    (h : Relation.ReflTransGen ConformingStep A B) (hA : DiskIntersections A.disks) :
    DiskIntersections B.disks := by
  induction h with
  | refl => exact hA
  | tail _ h ih =>
    obtain ⟨v,S,hS,rfl⟩ := h
    exact S.diskIntersections_of_conforming ih hS

end Paper2.Surfaces.HegdeThomas
