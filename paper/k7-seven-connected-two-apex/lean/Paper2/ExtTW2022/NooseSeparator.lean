module

public import Paper2.ExtTW2022.Linkage
import GraphMinor.Surface.DiscMerge
import GraphMinor.Surface.TriPath
import GraphMinor.Surface.SurfaceGraph

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

/-- When a disc meets the drawing only at vertices along its boundary,
walks that avoid those vertices cannot exit the disc. -/
theorem walk_start_mem_disc_of_avoids_boundary {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} (hS : IsClosedSurface S) (D : TWCrossingDrawing S G)
    {Δ : Set S} (hΔ : IsClosedDisc Δ)
    (hbd : discBd Δ ∩ D.support ⊆ range D.point)
    {x y : V} (p : G.Walk x y) (hy : D.point y ∈ Δ)
    (havoid : ∀ v ∈ p.support, D.point v ∉ discBd Δ) :
    D.point x ∈ Δ := by
  let : T2Space S := hS.2.1
  induction p with
  | nil => exact hy
  | @cons x z y hadj p ih =>
    have hz := ih hy (fun v hv => havoid v (by simp [hv]))
    let e : G.edgeSet := ⟨s(x, z), hadj⟩
    have hline := D.ends e (x := x) (y := z) rfl
    have hsupport : D.line e ⊆ D.support := fun a ha =>
      Or.inr (mem_iUnion.mpr ⟨e, ha⟩)
    have hdisj : Disjoint (D.line e) (discBd Δ) := by
      refine Set.disjoint_left.mpr ?_
      intro a ha hab
      obtain ⟨v, rfl⟩ := hbd ⟨hab, hsupport ha⟩
      have hv := (D.line_vertices e v).mp ha
      rcases Sym2.mem_iff.mp hv with he | he
      · exact havoid x (by simp) (he ▸ hab)
      · exact havoid z (by simp) (he ▸ hab)
    rcases hΔ.side (fun s => (hS.2.2 s).isManifoldPoint)
      hline.isPreconnected_self hdisj with hin | hout
    · exact (hin hline.left_mem).1
    · exact (Set.disjoint_left.mp hout hline.right_mem hz).elim

/-- The boundary of a disc surrounding the vortex and meeting the drawing
only at nodes is a separator between the society rim and the vortex. -/
theorem noose_meets_rim_vortex_walk {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
    {Ω : CyclicPerm V} (hS : IsClosedSurface S) (R : TWCylindricalRendition (S := S) G Ω)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hsub : Δ ⊆ R.rendition.disk)
    (hVortex : R.vortex ⊆ Δ) (hbd : discBd Δ ∩ R.support ⊆ R.point '' R.rendition.dec.nodes)
    {x y : V} (hx : x ∈ Ω.bar) (hy : y ∈ R.rendition.dec.boundary R.vortex)
    (p : G.Walk x y) : (twWalkVertices p ∩ R.rendition.dec.boundary Δ).Nonempty := by
  classical
  by_contra he
  have havoid (v : V) (hv : v ∈ p.support) : R.point v ∉ discBd Δ :=
    fun h => he ⟨v, hv, h⟩
  have hyΔ : R.point y ∈ Δ := hVortex (discBd_subset R.vortex hy)
  have hbd' : discBd Δ ∩ R.rendition.dec.drawing.support ⊆ range R.rendition.dec.drawing.point :=
    hbd.trans (image_subset_range _ _)
  have hxΔ : R.point x ∈ Δ :=
    walk_start_mem_disc_of_avoids_boundary hS R.rendition.dec.drawing hΔ hbd' p hyΔ havoid
  have hxInt : R.point x ∈ discInt Δ := ⟨hxΔ, havoid x p.start_mem_support⟩
  have hxBd : x ∈ R.rendition.dec.boundary R.rendition.disk := R.rendition.rim ▸ hx
  exact (discInt_mono (fun a => (hS.2.2 a).isManifoldPoint) hΔ hsub hxInt).2 hxBd

/-- If each source has two arms meeting only at the source and the arms
at distinct sources are disjoint, the source set is the unique
separator of size at most its cardinality. -/
theorem separator_eq_sources_of_two_arms {V : Type} [Finite V] {G : SimpleGraph V}
    {A B Z : Set V} (P : ∀ a : A, Fin 2 → PathFromTo G {a.val} B)
    (hSame : ∀ a : A, twWalkVertices (P a 0).walk ∩ twWalkVertices (P a 1).walk ⊆ {a.val})
    (hBetween : ∀ ⦃a b : A⦄, a ≠ b → ∀ i j,
      Disjoint (twWalkVertices (P a i).walk) (twWalkVertices (P b j).walk))
    (hsep : ∀ ⦃x y⦄, x ∈ A → y ∈ B → ∀ p : G.Walk x y,
      p.IsPath → (twWalkVertices p ∩ Z).Nonempty) (hZ : Z.ncard ≤ A.ncard) :
    Z = A := by
  have hhit (a : A) (i : Fin 2) : (twWalkVertices (P a i).walk ∩ Z).Nonempty := by
    have hfirst : (P a i).first = a.val := (P a i).first_mem
    exact hsep (hfirst.symm ▸ a.property) (P a i).last_mem (P a i).walk (P a i).isPath
  choose f hf using fun a => hhit a 0
  have hfInj : Function.Injective f := by
    intro a b hab
    by_contra hn
    exact Set.disjoint_left.mp (hBetween hn 0 0) (hf a).1 (hab.symm ▸ (hf b).1)
  have hfZ : range f = Z := by
    apply Set.eq_of_subset_of_ncard_le (range_subset_iff.mpr fun a => (hf a).2)
    rwa [ncard_range_of_injective hfInj, Nat.card_coe_set_eq]
  suffices hAZ : A ⊆ Z by exact (Set.eq_of_subset_of_ncard_le hAZ hZ).symm
  intro v hv
  let a : A := ⟨v, hv⟩
  have ha : a.val ∈ Z := by
    obtain ⟨w, hw⟩ := hhit a 1
    obtain ⟨b, hb⟩ := hfZ.symm ▸ hw.2
    have hba : b = a := by
      by_contra hn
      exact Set.disjoint_left.mp (hBetween hn 0 1) (hf b).1 (hb.symm ▸ hw.1)
    subst b
    have hw' : w = a.val := hSame a ⟨hb ▸ (hf a).1, hw.1⟩
    exact hw' ▸ hw.2
  exact ha

end Paper2.ExtTW2022
