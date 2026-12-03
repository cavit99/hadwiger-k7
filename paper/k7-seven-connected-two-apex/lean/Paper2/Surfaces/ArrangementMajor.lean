module

public import Paper2.Surfaces.ArrangementDiscs
public import Paper2.Surfaces.ProjectiveK6
import Paper2.Surfaces.ArcDrawing
import GraphMinor.Crossing.Sparse101
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! The two apex-number upper bounds used by Dvořák–Thomas localisation. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface SimpleGraph Set Topology

/-- Stereographic projection transports a plane embedding to a drawing on
the unit sphere used by Paper 2, keeping the original labels. -/
theorem sphere_embedding_of_plane_embedding {V : Type} {G : SimpleGraph V}
    (D : HP25.PlaneEmbedding G univ) : HasSurfaceEmbedding .sphere G := by
  classical
  let _ : T2Space SurfaceKind.sphere.Space :=
    inferInstanceAs (T2Space (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let pole : SurfaceKind.sphere.Space :=
    ⟨EuclideanSpace.single (0 : Fin 3) 1, by
      rw [mem_sphere_zero_iff_norm]
      simp [PiLp.norm_single]⟩
  let c := stereographic' 2 pole
  have ht : c.target = univ := stereographic'_target pole
  have hc : Continuous c.symm := continuousOn_univ.mp (ht ▸ c.continuousOn_symm)
  have hi : Function.Injective c.symm := by
    intro u v he
    exact c.symm.injOn (by rw [c.symm_source,ht]; trivial)
      (by rw [c.symm_source,ht]; trivial) he
  let plane : ℂ ≃ₜ EuclideanPlane := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let map : ℂ → SurfaceKind.sphere.Space := c.symm ∘ plane
  have hMap : Function.Injective map := hi.comp plane.injective
  have hContinuous : Continuous map := hc.comp plane.continuous
  let _ : Finite V := Set.finite_univ_iff.mp D.finite
  have hEnds (e : G.edgeSet) : ∃ uv : V × V, s(uv.1,uv.2) = e.val :=
    Sym2.mk_surjective e.val
  choose ends hEnds using hEnds
  have hAdj (e : G.edgeSet) : G.Adj (ends e).1 (ends e).2 :=
    show s((ends e).1,(ends e).2) ∈ G.edgeSet from (hEnds e).symm ▸ e.property
  have hLine (e : G.edgeSet) : IsLineWithEnds (D.line (ends e).1 (ends e).2)
      (D.pt (ends e).1) (D.pt (ends e).2) :=
    D.isLine (ends e).1 (mem_univ _) (ends e).2 (mem_univ _) (hAdj e)
  choose line hZero hOne using hLine
  let arc (e : G.edgeSet) (t : unitInterval) := map (line e t).val
  have hAvoid (e : G.edgeSet) (t : unitInterval) (ht : t ∈ arcInterior) (v : V) :
      arc e t ≠ map (D.pt v) := by
    intro he
    have h : (line e t).val = D.pt v := hMap he
    rcases D.avoid _ (mem_univ _) _ (mem_univ _) (hAdj e) v (mem_univ _)
      (h ▸ (line e t).property) with hV | hV
    · have ht0 := (line e).injective (Subtype.ext (h.trans ((congrArg D.pt hV).trans (hZero e).symm)))
      have h0 := ht.1
      rw [ht0] at h0
      exact (lt_irrefl (0 : ℝ)) h0
    · have ht1 := (line e).injective (Subtype.ext (h.trans ((congrArg D.pt hV).trans (hOne e).symm)))
      have h1 := ht.2
      rw [ht1] at h1
      exact (lt_irrefl (1 : ℝ)) h1
  let L : ArcLayout .sphere (fun (v : V) (e : G.edgeSet) => v ∈ e.val) := {
    point := ⟨map ∘ D.pt,fun _ _ he => D.injOn (mem_univ _) (mem_univ _) (hMap he)⟩
    first := fun e => (ends e).1
    last := fun e => (ends e).2
    incident := fun v e => by rw [← hEnds e,Sym2.mem_iff]
    arc := arc
    continuous := fun e => hContinuous.comp (continuous_subtype_val.comp (line e).continuous)
    injective := fun e _ _ h => (line e).injective (Subtype.ext (hMap h))
    at_first := fun e => congrArg map (hZero e)
    at_last := fun e => congrArg map (hOne e)
    avoids_vertices := by
      apply fun e => Set.disjoint_left.mpr ?_
      rintro _ ⟨t,ht,he⟩ ⟨v,rfl⟩
      exact hAvoid e t ht v he
    disjoint := by
      intro e f hne
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨t,ht,he⟩ ⟨u,_,hf⟩
      have h := hMap (he.trans hf.symm)
      have hPairs : s((ends e).1,(ends e).2) ≠ s((ends f).1,(ends f).2) :=
        fun h => hne (Subtype.ext ((hEnds e).symm.trans (h.trans (hEnds f))))
      obtain ⟨v,_,hv⟩ := D.inter _ (mem_univ _) _ (mem_univ _) _ (mem_univ _)
        _ (mem_univ _) (hAdj e) (hAdj f) hPairs
        ⟨(line e t).property,h.symm ▸ (line f u).property⟩
      exact hAvoid e t ht v (congrArg map hv.symm) }
  exact ⟨L.toLabelledDrawing⟩

/-- The sphere admits the four-clique. -/
theorem sphere_has_clique_four_embedding : HasSurfaceEmbedding .sphere (clique 4) := by
  by_contra h
  have hPlane : ¬ Nonempty (HP25.PlaneEmbedding (clique 4) univ) :=
    fun ⟨D⟩ => h (sphere_embedding_of_plane_embedding D)
  have hSize := Crossing.sec101Five_proved (clique 4) univ finite_univ
    (fun {_ _} _ => mem_univ _) hPlane
  rw [ncard_univ,Nat.card_fin] at hSize
  omega

/-- A drawing of a subsized clique is obtained by deleting the remaining
vertices from the seven-clique. -/
theorem apexNumber_clique_seven_le {k : ℕ} (hk : k ≤ 7) {s : SurfaceKind}
    (h : HasSurfaceEmbedding s (clique k)) : surfaceApexNumber (clique 7) s ≤ 7-k := by
  obtain ⟨D⟩ := h
  let e := Fin.castLEEmb hk
  let X : Set (Fin 7) := (range e)ᶜ
  have hX : X.ncard = 7-k := by
    rw [show X = (range e)ᶜ from rfl,ncard_compl,ncard_range_of_injective e.injective,
      Nat.card_fin,Nat.card_fin]
  let ee : Fin k ≃ ↥(Xᶜ : Set (Fin 7)) := by
    simpa only [X,compl_compl] using Equiv.ofInjective e e.injective
  let iso : delete (clique 7) X ≃g clique k := {
    toEquiv := ee.symm
    map_rel_iff' := by
      intro x y
      change ee.symm x ≠ ee.symm y ↔ x.val ≠ y.val
      exact ⟨fun h hn => h (congrArg ee.symm (Subtype.ext hn)),
        fun h hn => h (congrArg Subtype.val (ee.symm.injective hn))⟩ }
  exact Nat.sInf_le ⟨X,hX,⟨D.relabel iso⟩⟩

/-- The spherical major-apex bound used in Proposition 3.4. -/
theorem sphere_major_bound {n : ℕ} (h : n ≤ surfaceApexNumber (clique 7) .sphere - 1) : n ≤ 2 := by
  have hK : surfaceApexNumber (clique 7) .sphere ≤ 3 :=
    apexNumber_clique_seven_le (by decide) sphere_has_clique_four_embedding
  omega

/-- The projective major-apex bound used in Proposition 3.4. -/
theorem projective_major_bound {n : ℕ}
    (h : n ≤ surfaceApexNumber (clique 7) .projective - 1) : n = 0 := by
  have hK : surfaceApexNumber (clique 7) .projective ≤ 1 :=
    apexNumber_clique_seven_le (by decide) ProjectiveSquareMesh.projective_has_clique_six_embedding
  omega

end Paper2.Surfaces
