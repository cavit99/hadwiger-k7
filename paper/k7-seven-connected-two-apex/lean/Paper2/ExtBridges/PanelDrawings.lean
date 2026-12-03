module

public import Paper2.CapSociety
public import GraphMinor.GM09.ArcSides
import GraphMinor.GM09.DiscDrawing
public import GraphMinor.HP25.Embedding

public section

namespace Paper2.ExtBridges

open GraphMinor GraphMinor.Surface GraphMinor.HP25 Set Metric SimpleGraph

variable {V : Type} {G : SimpleGraph V} {A : Set V}

/-- Postcompose a plane embedding with a continuous injection defined on a
set containing its drawing. The vertices and the full edge lines are
transported by the same map. -/
@[expose] def mapPlaneEmbedding (E : PlaneEmbedding G A) {D : Set ℂ} (hU : E.U ⊆ D)
    (f : ℂ → ℂ) (hc : ContinuousOn f D) (hi : InjOn f D) : PlaneEmbedding G A where
  pt := f ∘ E.pt
  line := fun u v => f '' E.line u v
  finite := E.finite
  injOn := fun _ hu _ hv he => E.injOn hu hv (hi (hU (E.pt_mem_U hu)) (hU (E.pt_mem_U hv)) he)
  line_comm := fun u v => congrArg (fun L => f '' L) (E.line_comm u v)
  isLine := fun u hu v hv e =>
    GM09.IsLineWithEnds.image_of_injOn (E.isLine u hu v hv e)
      (hc.mono ((E.line_subset_U hu hv e).trans hU)) (hi.mono ((E.line_subset_U hu hv e).trans hU))
  inter := by
    rintro u hu v hv a ha b hb e e' hne z ⟨⟨q, hq, rfl⟩, r, hr, he⟩
    have hqr := hi (hU (E.line_subset_U ha hb e' hr)) (hU (E.line_subset_U hu hv e hq)) he
    obtain ⟨w, hw, hwq⟩ := E.inter u hu v hv a ha b hb e e' hne ⟨hq, hqr ▸ hr⟩
    exact ⟨w, hw, congrArg f hwq⟩
  avoid := by
    rintro u hu v hv e w hw ⟨q, hq, hqw⟩
    exact E.avoid u hu v hv e w hw
      (hi (hU (E.line_subset_U hu hv e hq)) (hU (E.pt_mem_U hw)) hqw ▸ hq)

theorem mapPlaneEmbedding_U (E : PlaneEmbedding G A) {D : Set ℂ} (hU : E.U ⊆ D)
    (f : ℂ → ℂ) (hc : ContinuousOn f D) (hi : InjOn f D) :
    (mapPlaneEmbedding E hU f hc hi).U = f '' E.U := by
  simp only [PlaneEmbedding.U, mapPlaneEmbedding, image_union, image_image, image_iUnion, Function.comp_def]

/-- Interpret an embedding of an induced graph as an embedding on its
vertex set in the host graph. -/
theorem lift_induced_embedding (E : PlaneEmbedding (G.induce A) univ) :
    ∃ F : PlaneEmbedding G A, F.U = E.U ∧
      (∀ u (hu : u ∈ A), F.pt u = E.pt ⟨u, hu⟩) ∧
      ∀ u v (hu : u ∈ A) (hv : v ∈ A), F.line u v = E.line ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  let pt (u : V) : ℂ := if h : u ∈ A then E.pt ⟨u, h⟩ else 0
  let L (u v : V) : Set ℂ :=
    if hu : u ∈ A then if hv : v ∈ A then E.line ⟨u, hu⟩ ⟨v, hv⟩ else ∅ else ∅
  have hpt (u : V) (hu : u ∈ A) : pt u = E.pt ⟨u, hu⟩ := by
    simp only [pt, dite_eq_left hu]
  have hL (u v : V) (hu : u ∈ A) (hv : v ∈ A) : L u v = E.line ⟨u, hu⟩ ⟨v, hv⟩ := by
    simp only [L, dite_eq_left hu, dite_eq_left hv]
  let F : PlaneEmbedding G A := {
    pt := pt
    line := L
    finite := finite_univ_iff.mp E.finite
    injOn := fun u hu v hv h =>
      congrArg Subtype.val (E.injOn trivial trivial ((hpt u hu).symm.trans (h.trans (hpt v hv))))
    line_comm := by
      intro u v
      by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [L, hu, hv, E.line_comm]
    isLine := by
      intro u hu v hv e
      rw [hL u v hu hv, hpt u hu, hpt v hv]
      exact E.isLine ⟨u, hu⟩ trivial ⟨v, hv⟩ trivial e
    inter := by
      intro u hu v hv x hx y hy e e' hne z hz
      have hne' : s(⟨u, hu⟩, ⟨v, hv⟩) ≠ (s(⟨x, hx⟩, ⟨y, hy⟩) : Sym2 A) :=
        fun h => hne (congrArg (Sym2.map Subtype.val) h)
      rw [hL u v hu hv, hL x y hx hy] at hz
      obtain ⟨w, ⟨hwu, hwx⟩, hw⟩ :=
        E.inter ⟨u, hu⟩ trivial ⟨v, hv⟩ trivial ⟨x, hx⟩ trivial ⟨y, hy⟩ trivial e e' hne' hz
      exact ⟨w.val, ⟨hwu.imp (congrArg Subtype.val) (congrArg Subtype.val),
        hwx.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩, (hpt w.val w.property).trans hw⟩
    avoid := by
      intro u hu v hv e w hw h
      rw [hL u v hu hv, hpt w hw] at h
      exact (E.avoid ⟨u, hu⟩ trivial ⟨v, hv⟩ trivial e ⟨w, hw⟩ trivial h).imp
        (congrArg Subtype.val) (congrArg Subtype.val)
  }
  refine ⟨F, ?_, hpt, hL⟩
  refine Subset.antisymm ?_ ?_
  · rintro z (⟨u, hu, rfl⟩ | hz)
    · change pt u ∈ E.U
      rw [hpt u hu]
      exact E.pt_mem_U trivial
    · simp only [mem_iUnion] at hz
      obtain ⟨u, hu, v, hv, e, hz⟩ := hz
      exact E.line_subset_U (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) trivial trivial e (hL u v hu hv ▸ hz)
  · rintro z (⟨u, _, rfl⟩ | hz)
    · rw [← hpt u.val u.property]
      exact F.pt_mem_U u.property
    · simp only [mem_iUnion] at hz
      obtain ⟨u, _, v, _, e, hz⟩ := hz
      apply F.line_subset_U u.property v.property e
      change z ∈ L u.val v.val
      rwa [hL u.val v.val u.property v.property]

/-- Shrink a unit-disc drawing away from the boundary circle except at
the marked vertices, which keep their prescribed positions. -/
theorem shrink_to_marked_contacts {k : ℕ} (S : DiscSociety G k) (E : PlaneEmbedding G univ)
    (hE : E.U ⊆ closedBall (0 : ℂ) 1) (θ : Fin k → ℝ)
    (hpt : ∀ i, E.pt (S.boundary i) = Complex.exp (-(θ i : ℂ) * Complex.I)) :
    ∃ E : PlaneEmbedding G univ, E.U ⊆ closedBall (0 : ℂ) 1 ∧
      (∀ i, E.pt (S.boundary i) = Complex.exp (-(θ i : ℂ) * Complex.I)) ∧
      E.U ∩ sphere (0 : ℂ) 1 = E.pt '' range S.boundary := by
  let D := closedBall (0 : ℂ) 1
  let F := E.pt '' range S.boundary
  have hD : IsClosedDisc D := isClosedDisc_closedBall.1
  have hBd : discBd D = sphere (0 : ℂ) 1 := isClosedDisc_closedBall.2
  have hU : E.U ⊆ D := hE
  have hFclosed : IsClosed F := ((Set.finite_range S.boundary).image E.pt).isClosed
  have hFsphere : F ⊆ sphere (0 : ℂ) 1 := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm, show E.pt (S.boundary i) = _ from hpt i]
    simp [Complex.norm_exp]
  have hFsub : F ⊆ discBd D := hBd.symm ▸ hFsphere
  obtain ⟨f, _, hcont, _, _, hinj, hf, hfix, hstrict⟩ :=
    GM09.exists_disc_shrink_map hD hFclosed hFsub
  let E' := mapPlaneEmbedding E hU f hcont hinj
  have hU' : E'.U = f '' E.U := mapPlaneEmbedding_U E hU f hcont hinj
  have hpts : ∀ i, E'.pt (S.boundary i) = E.pt (S.boundary i) :=
    fun i => hfix _ ⟨_, ⟨i, rfl⟩, rfl⟩
  refine ⟨E', hU'.symm ▸ (image_mono hU).trans hf, fun i => (hpts i).trans (hpt i), ?_⟩
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hzU, hzB⟩
    obtain ⟨q, hq, rfl⟩ := hU' ▸ hzU
    have hqF : q ∈ F := by
      by_contra hn
      exact (hstrict q ⟨hU hq, hn⟩).2 (hBd.symm ▸ hzB)
    obtain ⟨v, hv, rfl⟩ := hqF
    exact ⟨v, hv, rfl⟩
  · rintro _ ⟨v, ⟨i, rfl⟩, rfl⟩
    exact ⟨E'.pt_mem_U (mem_univ _), hpts i ▸ hFsphere ⟨_, ⟨i, rfl⟩, rfl⟩⟩

/-- A rural society has a drawing whose only boundary contacts are the
marked vertices, in their original clockwise order. -/
theorem rural_exact_contacts {k : ℕ} (S : DiscSociety G k) (h : S.Rural) :
    ∃ E : PlaneEmbedding G univ, E.U ⊆ closedBall (0 : ℂ) 1 ∧
      ClockwiseCircleOrder 1 (E.pt ∘ S.boundary) ∧
      E.U ∩ sphere (0 : ℂ) 1 = E.pt '' range S.boundary := by
  obtain ⟨E, hE, θ, hθ, hturn, hpt⟩ := h
  obtain ⟨F, hF, hfpt, hcontact⟩ :=
    shrink_to_marked_contacts S E (fun _ hz => mem_closedBall_zero_iff.mpr (hE hz)) θ
      (fun i => by simpa using hpt i)
  exact ⟨F, hF, ⟨θ, hθ, hturn, fun i => by simpa using hfpt i⟩, hcontact⟩

end Paper2.ExtBridges
