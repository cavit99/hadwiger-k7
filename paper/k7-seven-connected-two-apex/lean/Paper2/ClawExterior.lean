module

public import Paper2.ClawEuler
public import Paper2.PathFanGeometry
public import GraphMinor.Surface.PlaneDisc

/-! The spine and the leaf side of the claw-page drawing. -/

@[expose] public section

namespace Paper2

open Set SimpleGraph GraphMinor Topology

variable {V : Type} {G : SimpleGraph V} {q n : ℕ}
variable {D : RailDecomp G q (n + 1)} {a b : Fin (n + 1)} {hab : a < b}

namespace ClawDrawing

theorem point_in_drawing {A : Set V} (E : HP25.PlaneEmbedding G A) {v : V} (hv : v ∈ A) :
    E.pt v ∈ E.U := Or.inl (mem_image_of_mem _ hv)

theorem line_in_drawing {A : Set V} (E : HP25.PlaneEmbedding G A) {u v : V}
    (hu : u ∈ A) (hv : v ∈ A) (h : G.Adj u v) : E.line u v ⊆ E.U :=
  fun _ hz => Or.inr (mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨hu,
    mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, mem_iUnion.mpr ⟨h, hz⟩⟩⟩⟩⟩)

theorem line_image {Z L : Set ℂ} {x y : ℂ} {f : ℂ → ℂ}
    (hf : ContinuousOn f Z) (hi : InjOn f Z) (hL : L ⊆ Z)
    (line : Surface.IsLineWithEnds L x y) : Surface.IsLineWithEnds (f '' L) (f x) (f y) := by
  obtain ⟨e, e₀, e₁⟩ := line
  let g : unitInterval → ℂ := fun t => f (e t).val
  have hc : Continuous g := ((continuousOn_iff_continuous_domRestrict.mp (hf.mono hL))).comp e.continuous
  have hg : Function.Injective g := fun s t h =>
    e.injective (Subtype.ext (hi (hL (e s).property) (hL (e t).property) h))
  have hr : range g = f '' L := by
    ext z
    exact ⟨fun ⟨t, he⟩ => ⟨(e t).val, (e t).property, he⟩,
      fun ⟨y, hy, he⟩ => ⟨e.symm ⟨y, hy⟩, by
        change f (e (e.symm ⟨y, hy⟩)).val = z
        rw [e.apply_symm_apply]
        exact he⟩⟩
  let h := (hc.isClosedEmbedding hg).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  exact ⟨h, congrArg f e₀, congrArg f e₁⟩

/-- Push a drawing through a continuous injection on its entire drawn
set. The map need only be defined geometrically on that set. -/
def mapEmbedding {A : Set V} (E : HP25.PlaneEmbedding G A) (f : ℂ → ℂ)
    (hf : ContinuousOn f E.U) (hi : InjOn f E.U) : HP25.PlaneEmbedding G A where
  pt := f ∘ E.pt
  line := fun x y => f '' E.line x y
  finite := E.finite
  injOn := fun _ hu _ hv h => E.injOn hu hv (hi (point_in_drawing E hu) (point_in_drawing E hv) h)
  line_comm := fun u v => congrArg (fun s => f '' s) (E.line_comm u v)
  isLine := fun u hu v hv h => line_image hf hi (line_in_drawing E hu hv h) (E.isLine u hu v hv h)
  inter := by
    intro u hu v hv x hx y hy e e' hne z hz
    obtain ⟨⟨r, hr, er⟩, ⟨s, hs, es⟩⟩ := hz
    have eq := hi (line_in_drawing E hu hv e hr) (line_in_drawing E hx hy e' hs) (er.trans es.symm)
    obtain ⟨w, hw, ew⟩ := E.inter u hu v hv x hx y hy e e' hne ⟨hr, eq.symm ▸ hs⟩
    exact ⟨w, hw, (congrArg f ew).trans er⟩
  avoid := by
    intro u hu v hv h w hw hz
    obtain ⟨z, hz, eq⟩ := hz
    have e := hi (line_in_drawing E hu hv h hz) (point_in_drawing E hw) eq
    exact E.avoid u hu v hv h w hw (e ▸ hz)

theorem mapEmbedding_U {A : Set V} (E : HP25.PlaneEmbedding G A) (f : ℂ → ℂ)
    (hf : ContinuousOn f E.U) (hi : InjOn f E.U) :
    (mapEmbedding E f hf hi).U = f '' E.U := by
  ext z
  constructor
  · rintro (⟨x, hx, rfl⟩ | h)
    · exact ⟨E.pt x, point_in_drawing E hx, rfl⟩
    · obtain ⟨u, hu⟩ := mem_iUnion.mp h
      obtain ⟨hu', hu⟩ := mem_iUnion.mp hu
      obtain ⟨v, hv⟩ := mem_iUnion.mp hu
      obtain ⟨hv', hv⟩ := mem_iUnion.mp hv
      obtain ⟨e, r, hr, rfl⟩ := mem_iUnion.mp hv
      exact ⟨r, line_in_drawing E hu' hv' e hr, rfl⟩
  · rintro ⟨r, ⟨u, hu, rfl⟩ | h, rfl⟩
    · exact Or.inl ⟨u, hu, rfl⟩
    · obtain ⟨u, hu⟩ := mem_iUnion.mp h
      obtain ⟨hu', hu⟩ := mem_iUnion.mp hu
      obtain ⟨v, hv⟩ := mem_iUnion.mp hu
      obtain ⟨hv', hv⟩ := mem_iUnion.mp hv
      obtain ⟨e, hr⟩ := mem_iUnion.mp hv
      exact Or.inr (mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨hu', mem_iUnion.mpr ⟨v,
        mem_iUnion.mpr ⟨hv', mem_iUnion.mpr ⟨e, r, hr, rfl⟩⟩⟩⟩⟩)

/-- Move accidental contacts with the unit circle inwards. The two
spine ends and the chosen boundary vertices remain on the circle. -/
theorem squeeze_spine [Finite V] {A T : Set V} {x y : V} (p : G.Walk x y)
    (hpath : p.IsPath) (hlen : 0 < p.length) (hxy : x ≠ y)
    (hp : walkVertices p ⊆ A) (hT : T ⊆ A) (hd : Disjoint T (walkVertices p))
    (E : HP25.PlaneEmbedding G A) (hU : E.U ⊆ {z | ‖z‖ ≤ 1})
    (hx : ‖E.pt x‖ = 1) (hy : ‖E.pt y‖ = 1) (hBoundary : ∀ v ∈ T, ‖E.pt v‖ = 1) :
    ∃ E' : HP25.PlaneEmbedding G A, ∃ l r spine : unitInterval → ℂ,
      E'.U ⊆ Metric.closedBall 0 1 ∧ (∀ v ∈ T, ‖E'.pt v‖ = 1) ∧
      Surface.IsCut (Metric.sphere 0 1) l r spine ∧
      range spine = DrawnPath.lines E' p p.length := by
  classical
  let B := T ∪ {x, y}
  let : Fintype ↥B := Fintype.ofFinite ↥B
  let f (j : Fin (Fintype.card ↥B)) : ℂ := E.pt ((Fintype.equivFin ↥B).symm j).val
  have hmark : range f = E.pt '' B := by
    ext z
    exact ⟨fun ⟨j, e⟩ => ⟨((Fintype.equivFin ↥B).symm j).val,
      ((Fintype.equivFin ↥B).symm j).property, e⟩,
      fun ⟨v, hv, e⟩ => ⟨Fintype.equivFin ↥B ⟨v, hv⟩, by simpa [f] using e⟩⟩
  have subB : B ⊆ A := by
    rintro v (hv | rfl | hv)
    · exact hT hv
    · exact hp p.start_mem_support
    · obtain rfl := mem_singleton_iff.mp hv
      exact hp p.end_mem_support
  let s := PathFan.squeeze f
  let E' := mapEmbedding E s (PathFan.squeeze_continuous f).continuousOn
    (PathFan.squeeze_injective f).injOn
  have hU' : E'.U ⊆ Metric.closedBall 0 1 := by
    rw [mapEmbedding_U]
    rintro _ ⟨z, hz, rfl⟩
    exact mem_closedBall_zero_iff.mpr ((PathFan.squeeze_norm_le f z).trans (hU hz))
  have hnorm {v : V} (hm : v ∈ B) (hv : ‖E.pt v‖ = 1) : ‖E'.pt v‖ = 1 := by
    apply (PathFan.squeeze_at_disk_boundary f hv.le).mpr
    exact ⟨hv, hmark.symm ▸ mem_image_of_mem _ hm⟩
  have hShared {z : ℂ} (hz : z ∈ DrawnPath.lines E' p p.length) (hS : z ∈ Metric.sphere 0 1) :
      z = E'.pt x ∨ z = E'.pt y := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    change z ∈ s '' E.line (p.getVert j.val) (p.getVert (j.val + 1)) at hj
    obtain ⟨w, hw, rfl⟩ := hj
    have j₀ := hp (p.getVert_mem_support j.val)
    have j₁ := hp (p.getVert_mem_support (j.val + 1))
    have h₀ := p.adj_getVert_succ j.isLt
    have hw' := hU (line_in_drawing E j₀ j₁ h₀ hw)
    obtain ⟨_, hwmark⟩ := (PathFan.squeeze_at_disk_boundary f hw').mp
      (mem_sphere_zero_iff_norm.mp hS)
    obtain ⟨v, hv, rfl⟩ := hmark ▸ hwmark
    have hvp : v ∈ walkVertices p := by
      rcases E.avoid _ j₀ _ j₁ h₀ v (subB hv) hw with rfl | rfl
      all_goals exact p.getVert_mem_support _
    rcases hv with ht | rfl | h
    · exact (Set.disjoint_left.mp hd ht hvp).elim
    · exact Or.inl rfl
    · obtain rfl := mem_singleton_iff.mp h
      exact Or.inr rfl
  have hline : Surface.IsLineWithEnds (DrawnPath.lines E' p p.length) (E'.pt x) (E'.pt y) := by
    simpa only [Walk.getVert_length] using DrawnPath.isLine_lines E' p hpath hp hlen le_rfl
  obtain ⟨e, e₀, e₁⟩ := hline
  let spine : unitInterval → ℂ := fun t => (e t).val
  have drange : range spine = DrawnPath.lines E' p p.length := by
    ext v
    exact ⟨fun ⟨t, ht⟩ => ht ▸ (e t).property,
      fun hv => ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩⟩
  have spineArc : Surface.IsArcMap spine :=
    ⟨continuous_subtype_val.comp e.continuous, fun _ _ h => e.injective (Subtype.ext h)⟩
  obtain ⟨circle⟩ := Surface.oArc_sphere
  have ex : E'.pt x ∈ Metric.sphere 0 1 := mem_sphere_zero_iff_norm.mpr (hnorm (Or.inr (Or.inl rfl)) hx)
  have ey : E'.pt y ∈ Metric.sphere 0 1 := mem_sphere_zero_iff_norm.mpr (hnorm (Or.inr (Or.inr rfl)) hy)
  have ne : E'.pt x ≠ E'.pt y :=
    fun h => hxy (E'.injOn (hp p.start_mem_support) (hp p.end_mem_support) h)
  obtain ⟨left, right, hleft, hright, hl₀, hl₁, hr₀, hr₁, hunion, hmeet⟩ :=
    Surface.exists_two_arcs circle ex ey ne
  refine ⟨E', left, right, spine, hU', fun v hv => hnorm (Or.inl hv) (hBoundary v hv),
    ⟨hleft, hright, spineArc, hl₀.trans e₀.symm, hl₁.trans e₁.symm,
      hr₀.trans e₀.symm, hr₁.trans e₁.symm, fun h => ne (e₀.symm.trans (h.trans e₁)), hunion, hmeet, ?_⟩,
    drange⟩
  intro t ht₀ ht₁
  have hz : spine t ∈ DrawnPath.lines E' p p.length := drange ▸ mem_range_self t
  have norm_le : ‖spine t‖ ≤ 1 := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    exact mem_closedBall_zero_iff.mp
      (hU' (line_in_drawing E' (hp (p.getVert_mem_support _)) (hp (p.getVert_mem_support _))
        (p.adj_getVert_succ j.isLt) hj))
  rw [Surface.inner_sphere]
  apply mem_ball_zero_iff.mpr (lt_of_le_of_ne norm_le ?_)
  intro h
  rcases hShared hz (mem_sphere_zero_iff_norm.mpr h) with he | he
  · exact ht₀ (spineArc.2 (he.trans e₀.symm))
  · exact ht₁ (spineArc.2 (he.trans e₁.symm))

theorem spine_edge_on_lines {A : Set V} (E : HP25.PlaneEmbedding G A) {x y : V}
    (p : G.Walk x y) {u v : V} (he : s(u,v) ∈ p.edgeSet) :
    E.line u v ⊆ DrawnPath.lines E p p.length := by
  obtain ⟨j, hj, eq⟩ := (p.mk_mem_edges_iff_exists).mp he
  intro z hz
  refine mem_iUnion.mpr ⟨⟨j, hj⟩, ?_⟩
  rcases Sym2.eq_iff.mp eq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simpa only [h₁, h₂] using hz
  · simpa only [h₁, h₂, E.line_comm v u] using hz

theorem line_inter_spine {A : Set V} (E : HP25.PlaneEmbedding G A) {x y : V}
    (p : G.Walk x y) (hp : walkVertices p ⊆ A) {u v : V} (hu : u ∈ A) (hv : v ∈ A)
    (h : G.Adj u v) (he : s(u,v) ∉ p.edgeSet) :
    E.line u v ∩ DrawnPath.lines E p p.length ⊆ E.pt '' ({u,v} ∩ walkVertices p) := by
  rintro z ⟨h₁, h₂⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp h₂
  have hne : s(u,v) ≠ s(p.getVert j.val, p.getVert (j.val + 1)) :=
    fun h => he ((p.mk_mem_edges_iff_exists).mpr ⟨_, j.isLt, h.symm⟩)
  obtain ⟨q, ⟨hq, hq'⟩, rfl⟩ := E.inter u hu v hv _
    (hp (p.getVert_mem_support _)) _ (hp (p.getVert_mem_support _)) h
    (p.adj_getVert_succ j.isLt) hne ⟨h₁, hj⟩
  exact ⟨q, ⟨hq, by
    rcases hq' with rfl | h
    · exact p.getVert_mem_support _
    · obtain rfl := mem_singleton_iff.mp h
      exact p.getVert_mem_support _⟩, rfl⟩

theorem line_sdiff_ends_preconnected {L M : Set ℂ} {x y : ℂ}
    (h : Surface.IsLineWithEnds L x y) (hM : M ⊆ {x,y}) : IsPreconnected (L \ M) := by
  obtain ⟨e, e₀, e₁⟩ := h
  let f : unitInterval → ℂ := fun t => (e t).val
  have hf : Continuous f := continuous_subtype_val.comp e.continuous
  have inj : Function.Injective f := fun s t h => e.injective (Subtype.ext h)
  have hsubset : f ⁻¹' M ⊆ ({0,1} : Set unitInterval) := by
    intro t ht
    rcases hM ht with ht | ht
    · exact Or.inl (inj (ht.trans e₀.symm))
    · exact Or.inr (inj ((mem_singleton_iff.mp ht).trans e₁.symm))
  have himg : f '' (f ⁻¹' M)ᶜ = L \ M := by
    ext v
    constructor
    · rintro ⟨t, h, rfl⟩
      exact ⟨(e t).property,h⟩
    · intro hv
      refine ⟨e.symm ⟨v,hv.1⟩, ?_, congrArg Subtype.val (e.apply_symm_apply ⟨v,hv.1⟩)⟩
      show f (e.symm ⟨v,hv.1⟩) ∉ M
      change (e (e.symm ⟨v,hv.1⟩)).val ∉ M
      simpa using hv.2
  rw [← himg]
  apply IsPreconnected.image _ _ hf.continuousOn
  by_cases h₀ : (0 : unitInterval) ∈ f ⁻¹' M <;>
    by_cases h₁ : (1 : unitInterval) ∈ f ⁻¹' M
  · have he : (f ⁻¹' M)ᶜ = Ioo (0 : unitInterval) 1 := by
      ext t
      rw [Surface.mem_Ioo_iff_ne]
      exact ⟨fun h => ⟨fun e => h (e.symm ▸ h₀),fun e => h (e.symm ▸ h₁)⟩, fun ⟨h₀,h₁⟩ h =>
        (hsubset h).elim h₀ h₁⟩
    rw [he]
    exact isPreconnected_Ioo
  · have he : (f ⁻¹' M)ᶜ = Ioi (0 : unitInterval) := by
      ext t
      by_cases ht : t = (0 : unitInterval)
      · subst t
        simp [h₀]
      · have hmem : t ∉ f ⁻¹' M := fun h => (hsubset h).elim ht (fun e => h₁ (e ▸ h))
        have hpos : (0 : unitInterval) < t := lt_of_le_of_ne unitInterval.nonneg' (fun h => ht h.symm)
        exact iff_of_true hmem hpos
    rw [he]
    exact isPreconnected_Ioi
  · have he : (f ⁻¹' M)ᶜ = Iio (1 : unitInterval) := by
      ext t
      by_cases ht : t = (1 : unitInterval)
      · subst t
        simp [h₁]
      · have hmem : t ∉ f ⁻¹' M := fun h => (hsubset h).elim (fun e => h₀ (e ▸ h)) ht
        have hlt : t < (1 : unitInterval) := lt_of_le_of_ne unitInterval.le_one' ht
        exact iff_of_true hmem hlt
    rw [he]
    exact isPreconnected_Iio
  · have he : (f ⁻¹' M)ᶜ = Set.univ := by
      apply Set.eq_univ_of_forall
      intro t h
      exact (hsubset h).elim (fun e => h₀ (e ▸ h)) (fun e => h₁ (e ▸ h))
    rw [he]
    exact isPreconnected_univ

/-- The part of the drawing outside a proper spine crosscut lies on a
single side, and the retained boundary vertices remain on that side's
Jordan curve. -/
theorem choose_spine_side {A T : Set V} {x y : V} (p : G.Walk x y)
    (hlen : 0 < p.length) (hp : walkVertices p ⊆ A) (hT : T ⊆ A)
    (hconn : (G.induce (A \ walkVertices p)).Connected)
    (hinduced : ∀ u v, u ∈ walkVertices p → v ∈ walkVertices p → G.Adj u v → s(u,v) ∈ p.edgeSet)
    (E : HP25.PlaneEmbedding G A) (hU : E.U ⊆ Metric.closedBall 0 1)
    (hTboundary : ∀ v ∈ T, ‖E.pt v‖ = 1) {l r spine : unitInterval → ℂ}
    (cut : Surface.IsCut (Metric.sphere 0 1) l r spine)
    (hspine : range spine = DrawnPath.lines E p p.length) :
    ∃ F : Set ℂ, Surface.IsOArc F ∧ E.U ⊆ Surface.closedInner F ∧
      ∀ v ∈ walkVertices p ∪ T, E.pt v ∈ F := by
  let X := Metric.closedBall (0 : ℂ) 1 \ range spine
  let root : ↥(A \ walkVertices p) := Classical.choice hconn.nonempty
  let K := connectedComponentIn X (E.pt root.val)
  have outside (u : ↥(A \ walkVertices p)) : E.pt u.val ∈ X := by
    refine ⟨hU (point_in_drawing E u.property.1), fun h => u.property.2 ?_⟩
    exact DrawnPath.vertex_on_lines E p hp u.property.1 (hspine ▸ h)
  have ends {u v : V} {L : Set ℂ} (h : Surface.IsLineWithEnds L (E.pt u) (E.pt v)) :
      E.pt u ∈ L ∧ E.pt v ∈ L := by
    obtain ⟨a, a₀, a₁⟩ := h
    exact ⟨a₀ ▸ (a 0).property, a₁ ▸ (a 1).property⟩
  have segment {u v : V} (hu : u ∈ A) (hv : v ∈ A) (h : G.Adj u v) (he : s(u,v) ∉ p.edgeSet) :
      IsPreconnected (E.line u v \ range spine) ∧ E.line u v \ range spine ⊆ X := by
    have clip : E.line u v ∩ range spine ⊆ {E.pt u, E.pt v} := by
      rintro z hz
      obtain ⟨w, ⟨hw, _⟩, rfl⟩ := line_inter_spine E p hp hu hv h he (hspine ▸ hz)
      rcases hw with rfl | hw
      · exact Or.inl rfl
      · obtain rfl := mem_singleton_iff.mp hw
        exact Or.inr rfl
    have hset : E.line u v \ range spine = E.line u v \ (E.line u v ∩ range spine) := by
      ext z
      simp only [mem_sdiff, mem_inter_iff]
      tauto
    exact ⟨hset.symm ▸ line_sdiff_ends_preconnected (E.isLine u hu v hv h) clip,
      fun _ hz => ⟨hU (line_in_drawing E hu hv h hz.1), hz.2⟩⟩
  have reach (u : ↥(A \ walkVertices p)) : E.pt u.val ∈ K := by
    obtain ⟨w⟩ := hconn.preconnected root u
    have run {v t : ↥(A \ walkVertices p)} (w : (G.induce (A \ walkVertices p)).Walk v t)
        (hv : E.pt v.val ∈ K) : E.pt t.val ∈ K := by
      induction w with
      | nil => exact hv
      | @cons v u t h w ih =>
        have hE : G.Adj v.val u.val := h
        have he : s(v.val,u.val) ∉ p.edgeSet :=
          fun h => v.property.2 (p.fst_mem_support_of_mem_edges h)
        have seg := segment v.property.1 u.property.1 hE he
        have en := ends (E.isLine v.val v.property.1 u.val u.property.1 hE)
        have hop := seg.1.subset_connectedComponentIn ⟨en.1,(outside v).2⟩ seg.2 ⟨en.2,(outside u).2⟩
        apply ih
        change E.pt u.val ∈ connectedComponentIn X (E.pt root.val)
        rw [connectedComponentIn_eq hv]
        exact hop
    exact run w (mem_connectedComponentIn (outside root))
  have choose_side {d : unitInterval → ℂ} (hF : Surface.IsOArc (Surface.side d spine))
      (hK : K = Surface.closedInner (Surface.side d spine) \ range spine)
      (hFsub : Surface.side d spine ⊆ Metric.closedBall 0 1) :
      ∃ F : Set ℂ, Surface.IsOArc F ∧ E.U ⊆ Surface.closedInner F ∧
        ∀ v ∈ walkVertices p ∪ T, E.pt v ∈ F := by
    let F := Surface.side d spine
    have inSide {z : ℂ} (hz : z ∈ range spine) : z ∈ F := Or.inr hz
    have vertex_in {u : V} (hu : u ∈ A) : E.pt u ∈ Surface.closedInner F := by
      by_cases ht : u ∈ walkVertices p
      · exact Or.inr (inSide (hspine.symm ▸ DrawnPath.pt_mem_lines E p hlen hp ht))
      · exact (hK ▸ reach ⟨u,hu,ht⟩).1
    have drawn_in : E.U ⊆ Surface.closedInner F := by
      rintro z (⟨u, hu, rfl⟩ | h)
      · exact vertex_in hu
      · obtain ⟨u, hu⟩ := mem_iUnion.mp h
        obtain ⟨hu', hu⟩ := mem_iUnion.mp hu
        obtain ⟨v, hv⟩ := mem_iUnion.mp hu
        obtain ⟨hv', hv⟩ := mem_iUnion.mp hv
        obtain ⟨hE, hz⟩ := mem_iUnion.mp hv
        by_cases hzs : z ∈ range spine
        · exact Or.inr (inSide hzs)
        have near {a b : V} (ha : a ∈ A) (hb : b ∈ A) (e : G.Adj a b)
            (hNot : a ∉ walkVertices p) (hline : z ∈ E.line a b) : z ∈ Surface.closedInner F := by
          let av : ↥(A \ walkVertices p) := ⟨a,ha,hNot⟩
          have hne : s(a,b) ∉ p.edgeSet := fun g => hNot (p.fst_mem_support_of_mem_edges g)
          have seg := segment ha hb e hne
          have en := ends (E.isLine a ha b hb e)
          have hop := seg.1.subset_connectedComponentIn ⟨en.1,(outside av).2⟩ seg.2 ⟨hline,hzs⟩
          have hmem : z ∈ K := by
            change z ∈ connectedComponentIn X (E.pt root.val)
            rw [connectedComponentIn_eq (reach av)]
            exact hop
          exact (hK ▸ hmem).1
        by_cases hu₀ : u ∈ walkVertices p
        · by_cases hv₀ : v ∈ walkVertices p
          · exact (hzs (hspine.symm ▸ spine_edge_on_lines E p (hinduced u v hu₀ hv₀ hE) hz)).elim
          · exact near hv' hu' hE.symm hv₀ (E.line_comm u v ▸ hz)
        · exact near hu' hv' hE hu₀ hz
    refine ⟨F, hF, drawn_in, ?_⟩
    rintro v (hv | hv)
    · exact inSide (hspine.symm ▸ DrawnPath.pt_mem_lines E p hlen hp hv)
    · rcases vertex_in (hT hv) with hi | hF'
      · have hJ := Surface.isJordanParts hF.some
        have hin : Surface.inner F ⊆ Metric.closedBall (0 : ℂ) 1 :=
          fun z hz => Surface.closedInner_subset_closedBall hF hFsub (Or.inl hz)
        have hb := interior_maximal hin hJ.isOpen_inner hi
        rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, hTboundary v hv] at hb
        exact (lt_irrefl _ hb).elim
      · exact hF'
  obtain ⟨circle⟩ := Surface.oArc_sphere
  have parts := cut.components (Surface.isJordanParts circle)
  have hK : K ∈ Surface.componentsIn X := ⟨E.pt root.val, outside root, rfl⟩
  have eqParts : Surface.componentsIn X =
      {Surface.closedInner (Surface.side l spine) \ range spine,
        Surface.closedInner (Surface.side r spine) \ range spine} := by
    simpa only [X, Surface.closedInner_sphere] using parts.2.1
  rw [eqParts] at hK
  have side_sub {d : unitInterval → ℂ} (hd : range d ⊆ Metric.sphere (0 : ℂ) 1) :
      Surface.side d spine ⊆ Metric.closedBall 0 1 := by
    rintro z (hz | hz)
    · exact Metric.sphere_subset_closedBall (hd hz)
    · rw [hspine] at hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      exact hU (line_in_drawing E (hp (p.getVert_mem_support _)) (hp (p.getVert_mem_support _))
        (p.adj_getVert_succ j.isLt) hj)
  rcases hK with hK | hK
  · exact choose_side cut.oArc_side hK (side_sub (fun _ hz => cut.union ▸ Or.inl hz))
  · exact choose_side cut.symm.oArc_side (mem_singleton_iff.mp hK)
      (side_sub (fun _ hz => cut.union ▸ Or.inr hz))

/-- Move a closed Jordan domain and its marked vertices to the unit
disc, with its marked vertices on the circle. -/
theorem reparametrise_closed_side {A T : Set V} {F : Set ℂ}
    (E : HP25.PlaneEmbedding G A) (hF : Surface.IsOArc F)
    (hU : E.U ⊆ Surface.closedInner F) (hT : ∀ v ∈ T, E.pt v ∈ F) :
    ∃ E' : HP25.PlaneEmbedding G A, E'.U ⊆ {z | ‖z‖ ≤ 1} ∧ ∀ v ∈ T, ‖E'.pt v‖ = 1 := by
  obtain ⟨e⟩ := hF
  obtain ⟨circle⟩ := Surface.oArc_sphere
  obtain ⟨f₀,k₀,bm,_⟩ := Surface.exists_bdMatch (e.symm.trans circle)
  obtain ⟨f, k, map, hboundary⟩ :=
    Surface.exists_bdMatch_closedInner ⟨e⟩ ⟨circle⟩ bm
  have continuous : ContinuousOn f E.U := map.2.2.2.2.1.mono hU
  have inj : InjOn f E.U := fun _ hx _ hy h =>
    ((map.leftInvOn (hU hx)).symm.trans ((congrArg k h).trans (map.leftInvOn (hU hy))))
  let E' := mapEmbedding E f continuous inj
  refine ⟨E', ?_, ?_⟩
  · rw [mapEmbedding_U]
    rintro _ ⟨z,hz,rfl⟩
    exact mem_closedBall_zero_iff.mp (Surface.closedInner_sphere ▸ map.1 (hU hz))
  · intro v hv
    change ‖f (E.pt v)‖ = 1
    rw [hboundary (hT v hv)]
    exact mem_sphere_zero_iff_norm.mp (bm.1 (hT v hv))

end ClawDrawing

namespace IsolatedRailClaw

variable (C : IsolatedRailClaw D hab) (i : Fin 3)

theorem leaf_disjoint_spine : Disjoint (C.leaf i) C.spine :=
  D.route_disjoint hab.le hab.le (fun h => Fin.succ_ne_zero i (C.label.injective h))

/-- Deleting the spine leaves a connected page interior because every
retained bridge component attaches to the leaf. -/
theorem page_interior_connected : (G.induce (C.page i \ C.spine)).Connected := by
  let U := C.page i \ C.spine
  have hLeaf : C.leaf i ⊆ U := fun _ h =>
    ⟨C.leaf_subset_page i h, Set.disjoint_left.mp (C.leaf_disjoint_spine i) h⟩
  let p := D.route hab.le (C.label i.succ)
  let root : U := ⟨D.contact a (C.label i.succ), hLeaf p.start_mem_support⟩
  have leaf (x : U) (hx : x.val ∈ C.leaf i) : (G.induce U).Reachable root x := by
    classical
    let path := p.takeUntil x.val hx
    let pathIn := path.induce U (fun _ h => hLeaf (p.support_takeUntil_subset_support hx h))
    exact pathIn.reachable
  have reaches (x : U) : (G.induce U).Reachable root x := by
    rcases x.property.1 with (hs | hl) | ho
    · exact (x.property.2 hs).elim
    · exact leaf x hl
    · obtain ⟨B, hB⟩ := mem_iUnion.mp ho
      obtain ⟨hatt, z, hz, hzx⟩ := mem_iUnion.mp hB
      have attached := hatt
      obtain ⟨u, hu, w, hw, e⟩ := hatt
      let f : B.toSimpleGraph →g G.induce U :=
        ⟨fun v => ⟨v.val.val, C.mem_offRail_page attached v.property,
          D.outside_on_rail hab.le v.val.property (C.label 0)⟩, fun h => h⟩
      have he : (G.induce U).Adj ⟨u, hLeaf hu⟩ (f ⟨w,hw⟩) := e.symm
      have heq : f ⟨z,hz⟩ = x := Subtype.ext hzx
      have hpath := (B.connected_toSimpleGraph.preconnected ⟨w,hw⟩ ⟨z,hz⟩).map f
      exact (leaf ⟨u,hLeaf hu⟩ hu).trans (he.reachable.trans (heq ▸ hpath))
  let : Nonempty U := ⟨root⟩
  exact { preconnected := fun x y => (reaches x).symm.trans (reaches y) }

variable {m : ℕ} (f : Fin m ↪ V) (hm : 0 < m)

local notation "R" => C.augmentedBoundary i f hm

def pullRealDrawing (E : HP25.PlaneEmbedding (ClawAugmentation.graph G f) (R).vertices) :
    HP25.PlaneEmbedding G (C.page i) where
  pt := E.pt ∘ Sum.inl
  line := fun x y => E.line (.inl x) (.inl y)
  finite := (E.finite.preimage Sum.inl_injective.injOn).subset
    (fun _ h => (C.real_mem_augmentedBoundary i f hm).mpr h)
  injOn := fun _ hx _ hy e => Sum.inl_injective
    (E.injOn ((C.real_mem_augmentedBoundary i f hm).mpr hx) ((C.real_mem_augmentedBoundary i f hm).mpr hy) e)
  line_comm := fun x y => E.line_comm (.inl x) (.inl y)
  isLine := fun u hu v hv h => E.isLine (.inl u)
    ((C.real_mem_augmentedBoundary i f hm).mpr hu) (.inl v) ((C.real_mem_augmentedBoundary i f hm).mpr hv) h
  inter := by
    intro x hx y hy u hu v hv e e' hne z hz
    let mem {x : V} := (C.real_mem_augmentedBoundary i f hm (x := x)).mpr
    obtain ⟨w, ⟨hw,hw'⟩,rfl⟩ := E.inter _ (mem hx) _ (mem hy) _ (mem hu) _ (mem hv)
      (show (ClawAugmentation.graph G f).Adj (.inl x) (.inl y) from e)
      (show (ClawAugmentation.graph G f).Adj (.inl u) (.inl v) from e')
      (fun h => hne (Sym2.map.injective Sum.inl_injective h)) hz
    have pull {x y : V} : ∀ ⦃w : V ⊕ Fin (m + 1)⦄,
        w ∈ ({Sum.inl x, Sum.inl y} : Set (V ⊕ Fin (m + 1))) →
        ∃ v ∈ ({x,y} : Set V), Sum.inl v = w := by
      rintro w (rfl | h)
      · exact ⟨x, Or.inl rfl, rfl⟩
      · obtain rfl := mem_singleton_iff.mp h
        exact ⟨y, Or.inr rfl, rfl⟩
    obtain ⟨a,ha,rfl⟩ := pull hw
    obtain ⟨b,hb,e⟩ := pull hw'
    exact ⟨a, ⟨ha, Sum.inl_injective e ▸ hb⟩, rfl⟩
  avoid := by
    intro x hx y hy h v hv hv'
    let mem {x : V} := (C.real_mem_augmentedBoundary i f hm (x := x)).mpr
    exact (E.avoid _ (mem hx) _ (mem hy)
      (show (ClawAugmentation.graph G f).Adj (.inl x) (.inl y) from h) _ (mem hv) hv').imp
      (fun h => Sum.inl_injective h) (fun h => Sum.inl_injective h)

theorem pullRealDrawing_U (E : HP25.PlaneEmbedding (ClawAugmentation.graph G f) (R).vertices) :
    (C.pullRealDrawing i f hm E).U ⊆ E.U := by
  rintro z (⟨u,hu,rfl⟩ | h)
  · exact ClawDrawing.point_in_drawing E ((C.real_mem_augmentedBoundary i f hm).mpr hu)
  · obtain ⟨u, hu⟩ := mem_iUnion.mp h
    obtain ⟨hu', hu⟩ := mem_iUnion.mp hu
    obtain ⟨v, hv⟩ := mem_iUnion.mp hu
    obtain ⟨hv', hv⟩ := mem_iUnion.mp hv
    obtain ⟨e, hz⟩ := mem_iUnion.mp hv
    exact ClawDrawing.line_in_drawing E ((C.real_mem_augmentedBoundary i f hm).mpr hu')
      ((C.real_mem_augmentedBoundary i f hm).mpr hv') (show (ClawAugmentation.graph G f).Adj (.inl u) (.inl v) from e) hz

/-- After deleting the dummy chain, both real rails can be put on
the boundary of a single closed disc with the whole real page inside. -/
theorem real_page_disc [Finite V] (D₀ : (R).DiscDrawing)
    (stable : C.hostBoundary.inducedLinkage.StableBridges) :
    ∃ E : HP25.PlaneEmbedding G (C.page i),
      E.U ⊆ {z | ‖z‖ ≤ 1} ∧ ∀ v ∈ C.spine ∪ C.leaf i, ‖E.pt v‖ = 1 := by
  let E := C.pullRealDrawing i f hm D₀.embedding
  let p := D.route hab.le (C.label 0)
  have hlen : 0 < p.length := Walk.not_nil_iff_lt_length.mp (fun h => C.advancing 0 h.eq)
  have hu : E.U ⊆ {z | ‖z‖ ≤ 1} := (C.pullRealDrawing_U i f hm D₀.embedding).trans D₀.contained
  have hleft : ‖E.pt (D.contact a (C.label 0))‖ = 1 := by
    obtain ⟨θ,_,_,hθ⟩ := D₀.boundary_order
    let j : Fin (3 + 3) := finSumFinEquiv (.inl (1 : Fin 3))
    have eq := hθ j
    change ‖D₀.embedding.pt ((R).left 1)‖ = 1
    have hleft : (R).left 1 = (R).discBoundary j := by
      unfold SectionRailBoundary.discBoundary j
      rw [Equiv.symm_apply_apply]
      rfl
    rw [hleft, show D₀.embedding.pt ((R).discBoundary j) = _ from eq]
    simp [Complex.norm_exp, Complex.mul_re]
  have hright : ‖E.pt (D.contact b (C.label 0))‖ = 1 := by
    obtain ⟨θ,_,_,hθ⟩ := D₀.boundary_order
    let j : Fin (3 + 3) := finSumFinEquiv (.inr (1 : Fin 3).rev)
    have eq := hθ j
    change ‖D₀.embedding.pt ((R).right 1)‖ = 1
    have hright : (R).right 1 = (R).discBoundary j := by
      unfold SectionRailBoundary.discBoundary j
      rw [Equiv.symm_apply_apply]
      simp
    rw [hright, show D₀.embedding.pt ((R).discBoundary j) = _ from eq]
    simp [Complex.norm_exp, Complex.mul_re]
  have hleaf (v : V) (hv : v ∈ C.leaf i) : ‖E.pt v‖ = 1 :=
    D₀.long_sides 2 (Or.inr rfl) (Or.inl (mem_image_of_mem _
      ((C.augmented_leaf i f hm).symm ▸ mem_image_of_mem _ hv)))
  obtain ⟨E', l, r, spine, hU', hleaf', cut, eq⟩ :=
    ClawDrawing.squeeze_spine p (D.route_isPath hab.le (C.label 0)) hlen (C.advancing 0)
      (C.spine_subset_page i) (C.leaf_subset_page i) (C.leaf_disjoint_spine i) E hu hleft hright hleaf
  obtain ⟨F,hF,hdraw,hmark⟩ := ClawDrawing.choose_spine_side p hlen
    (C.spine_subset_page i) (C.leaf_subset_page i) (C.page_interior_connected i)
    (fun _ _ hx hy h => C.hostBoundary.same_rail_edge_used_of_stable stable (i := 0) hx hy h)
    E' hU' hleaf' cut eq
  exact ClawDrawing.reparametrise_closed_side E' hF hdraw hmark

end IsolatedRailClaw

end Paper2
