module

public import Paper2.ExtNT2016.CrossLift
public import Paper2.ExtNT2016.TripodCores
public import Paper2.ExtNT2016.LocalVaneProtection

/-! A first contact inside a component shared by two exceptional cores. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

/-- An outside attachment of a common connected component can be
joined to one of two disjoint connected cores while avoiding the other. -/
theorem exists_shared_core_escape [Finite V] {D E C : Set V}
    (hD : (G.induce D).Connected) (hE : (G.induce E).Preconnected)
    (hC : (G.induce C).Connected) (hDC : D ⊆ C) (hEC : E ⊆ C) (hDE : Disjoint D E)
    {y : V} (hy : y ∉ C) (hyC : ∃ z ∈ C, G.Adj y z) :
    (∃ D' ⊆ C, D ⊆ D' ∧ (G.induce D').Connected ∧ Disjoint D' E ∧ ∃ z ∈ D', G.Adj y z) ∨
      ∃ E' ⊆ C, E ⊆ E' ∧ E.Nonempty ∧ (G.induce E').Connected ∧ Disjoint E' D ∧
        ∃ z ∈ E', G.Adj y z := by
  classical
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨u, hu, hyu⟩ := hyC
  obtain ⟨⟨v, hv⟩⟩ := hD.nonempty
  obtain ⟨w⟩ := hC.preconnected ⟨u, hu⟩ ⟨v, hDC hv⟩
  let f : G.induce C →g G := (Embedding.induce C).toHom
  let p₀ : G.Walk u v := w.toPath.val.map f
  have hp₀C (x : V) (hx : x ∈ p₀.support) : x ∈ C := by
    change x ∈ (w.toPath.val.map f).support at hx
    rw [Walk.support_map] at hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact z.property
  let p := p₀.cons hyu
  have hp : p.IsPath := (w.toPath.property.map Subtype.val_injective).cons
    (fun h => hy (hp₀C y h))
  have hpC (x : V) (hx : x ∈ p.support) : x = y ∨ x ∈ C :=
    (List.mem_cons.mp hx).imp id (hp₀C x)
  let targets := Finset.univ.filter fun x : V => x ∈ D ∪ E
  have htargets {x : V} : x ∈ targets ↔ x ∈ D ∪ E := by simp [targets]
  have hhit : (targets.filter fun x => x ∈ p.support).Nonempty :=
    ⟨v, Finset.mem_filter.mpr ⟨htargets.mpr (Or.inl hv), p.end_mem_support⟩⟩
  obtain ⟨z, hzt, hz, hfirst⟩ := p.exists_mem_support_forall_mem_support_imp_eq targets hhit
  let q := (p.takeUntil z hz).reverse
  have hq : q.IsPath := (hp.takeUntil hz).reverse
  have hzC : z ∈ C := (htargets.mp hzt).elim (fun h => hDC h) (fun h => hEC h)
  have hqN : ¬ q.Nil := fun h => hy (h.eq ▸ hzC)
  let W := walkPrefixVerts q
  have hWq : W ⊆ {x | x ∈ q.support} := fun _ hx => (q.isSubwalk_take _).support_subset hx
  have hWprefix (x : V) (hx : x ∈ W) : x ∈ (p.takeUntil z hz).support := by
    have h := hWq hx
    change x ∈ (p.takeUntil z hz).reverse.support at h
    rw [Walk.support_reverse, List.mem_reverse] at h
    exact h
  have hWC : W ⊆ C := by
    intro x hx
    rcases hpC x (p.support_takeUntil_subset_support hz (hWprefix x hx)) with he | hc
    · have he' := Set.ext_iff.mp (walkPrefix_eq q hq hqN) x
      exact ((he'.mp hx).elim (fun h => hy ((he.symm.trans h).symm ▸ hzC))
        (fun h => h.2.2 he)).elim
    · exact hc
  have hzW : z ∈ W := q.dropLast.start_mem_support
  have hyW : ∃ x ∈ W, G.Adj y x :=
    ⟨q.penultimate, q.dropLast.end_mem_support, (q.adj_penultimate hqN).symm⟩
  have hfirst' (x : V) (hx : x ∈ D ∪ E) (hxW : x ∈ W) : x = z :=
    hfirst x (htargets.mpr hx) (hWprefix x hxW)
  rcases htargets.mp hzt with hzD | hzE
  · refine Or.inl ⟨D ∪ W, union_subset hDC hWC, subset_union_left,
      induce_union_connected hD.preconnected q.dropLast.connected_induce_support.preconnected
        ⟨z, hzD, hzW⟩, ?_, ?_⟩
    · apply Set.disjoint_left.mpr
      rintro x (hx | hx) hxE
      · exact Set.disjoint_left.mp hDE hx hxE
      · exact Set.disjoint_left.mp hDE ((hfirst' x (Or.inr hxE) hx).symm ▸ hzD) hxE
    · obtain ⟨x, hx, hh⟩ := hyW
      exact ⟨x, Or.inr hx, hh⟩
  · refine Or.inr ⟨E ∪ W, union_subset hEC hWC, subset_union_left, ⟨z, hzE⟩,
      induce_union_connected hE q.dropLast.connected_induce_support.preconnected
        ⟨z, hzE, hzW⟩, ?_, ?_⟩
    · apply Set.disjoint_left.mpr
      rintro x (hx | hx) hxD
      · exact Set.disjoint_left.mp hDE hxD hx
      · exact Set.disjoint_left.mp hDE hxD ((hfirst' x (Or.inl hxD) hx).symm ▸ hzE)
    · obtain ⟨x, hx, hh⟩ := hyW
      exact ⟨x, Or.inr hx, hh⟩

variable {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

/-- A pair of exceptional cores either stays local or has an escaping
attachment at one of the cores. -/
def AdjacentExceptionAlternative {b d : V} (S : LadderSubdivision G) (hubs : Fin 2 ↪ V)
    (v : LadderVertex) (F : LadderFace) (D : Set V) (Q : OffLadderPath S b d) : Prop :=
  ((D ⊆ localExterior S hubs v ∧ walkInterior Q.walk ⊆ localExterior S hubs v) ∨
    ∃ y ∈ F.boundary S, y ∉ starVertices S v ∧
      ∃ B : Set V, B ⊆ (S.carrier.verts ∪ range hubs)ᶜ ∧ (G.induce B).Connected ∧
        Disjoint B D ∧ (∃ x ∈ B, G.Adj b x) ∧ ∃ x ∈ B, G.Adj y x) ∨
    ∃ y ∈ F.boundary S, y ∉ starVertices S v ∧ ∃ x ∈ D, G.Adj y x

/-- The two exceptional cores can share a component. In that case
assign the exterior connector to whichever core it meets first. -/
theorem exists_adjacent_exception_alternative_of_shared_component [Finite V]
    {b d : V} (v : LadderVertex) (F : LadderFace) (Q : OffLadderPath S b d) {C D : Set V}
    (hconn : (G.induce C).Connected) (hC : C ⊆ (S.carrier.verts ∪ range hubs)ᶜ)
    (hDconn : (G.induce D).Connected) (hDC : D ⊆ C)
    (hQC : walkInterior Q.walk ⊆ C) (hDQ : Disjoint D {x | x ∈ Q.walk.support})
    (hCmode : C ⊆ localExterior S hubs v ∨
      ∃ y ∈ F.boundary S, y ∉ starVertices S v ∧ ∃ x ∈ C, G.Adj y x) :
    ∃ D' ⊆ C, D ⊆ D' ∧ (G.induce D').Connected ∧ Disjoint D' {x | x ∈ Q.walk.support} ∧
      AdjacentExceptionAlternative S hubs v F D' Q := by
  let E := walkInterior Q.walk
  rcases hCmode with hLoc | ⟨y, hy, hyv, hyC⟩
  · exact ⟨D, hDC, subset_rfl, hDconn, hDQ, Or.inl (Or.inl ⟨hDC.trans hLoc, hQC.trans hLoc⟩)⟩
  · have hE : (G.induce E).Preconnected := by
      by_cases h : E.Nonempty
      · exact (walk_interior_connected Q.walk Q.isPath Q.nontrivial h).preconnected
      · exact fun x _ => (h ⟨x.val, x.property⟩).elim
    have hyOut : y ∉ C := fun h => hC h (Or.inl (F.boundary_subset S hy))
    have hDE : Disjoint D E := Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp hDQ hx hy.1
    rcases exists_shared_core_escape hDconn hE hconn hDC hQC hDE hyOut hyC with
      ⟨D', hD'C, hDD', hD'conn, hD'E, hD'y⟩ | ⟨E', hE'C, hEE', hEn, hE'conn, hE'D, hE'y⟩
    · refine ⟨D', hD'C, hDD', hD'conn, ?_, Or.inr ⟨y, hy, hyv, hD'y⟩⟩
      apply Set.disjoint_left.mpr
      intro x hx hx'
      by_cases he : x = b
      · exact hC (hD'C hx) (Or.inl (he.symm ▸ Q.start_mem))
      · by_cases hf : x = d
        · exact hC (hD'C hx) (Or.inl (hf.symm ▸ Q.end_mem))
        · exact Set.disjoint_left.mp hD'E hx ⟨hx', he, hf⟩
    · have hlong : 1 < Q.walk.length := by
        obtain ⟨x, hx⟩ := hEn
        obtain ⟨j, hj, hj'⟩ := Walk.mem_support_iff_exists_getVert.mp hx.1
        have hj₀ : j ≠ 0 := fun h => hx.2.1 (hj.symm.trans (h.symm ▸ Q.walk.getVert_zero))
        have hj₁ : j ≠ Q.walk.length := fun h => hx.2.2 (hj.symm.trans (h.symm ▸ Q.walk.getVert_length))
        omega
      have h1 : Q.walk.getVert 1 ∈ E :=
        ⟨Q.walk.getVert_mem_support _, fun h => (by decide : 1 ≠ 0)
          ((Q.isPath.getVert_eq_start_iff hlong.le).mp h),
          fun h => hlong.ne ((Q.isPath.getVert_eq_end_iff hlong.le).mp h)⟩
      have hb1 := Q.walk.adj_getVert_succ (i := 0) (show 0 < Q.walk.length by omega)
      rw [Q.walk.getVert_zero] at hb1
      exact ⟨D, hDC, subset_rfl, hDconn, hDQ, Or.inl (Or.inr
        ⟨y, hy, hyv, E', hE'C.trans hC, hE'conn, hE'D, ⟨_, hEE' h1, hb1⟩, hE'y⟩)⟩

end Paper2.ExtNT2016
