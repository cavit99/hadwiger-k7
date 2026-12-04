module

public import Paper2.PathFanGeometry

/-! Exterior fans on both boundary rails of a disc block. -/

@[expose] public section

namespace Paper2

open Set Topology SimpleGraph GraphMinor AnnulusCleanup

namespace SectionRailBoundary

variable {V : Type} {G : SimpleGraph V} {t : ℕ} {R : SectionRailBoundary G t}

theorem range_discBoundary : range R.discBoundary = R.portals := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    unfold discBoundary
    rcases finSumFinEquiv.symm a with i | i
    · exact R.left_mem_portal _
    · exact R.right_mem_portal _
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨finSumFinEquiv (.inl i), by unfold discBoundary; rw [Equiv.symm_apply_apply]; simp⟩
    · exact ⟨finSumFinEquiv (.inr i.rev), by unfold discBoundary; rw [Equiv.symm_apply_apply]; simp⟩

theorem side_arcs_with_endpoints (ht : 2 ≤ t) (D : R.DiscDrawing) :
    ∀ s : Fin 2, ∃ A : PathFan.SideArc (D.embedding.pt ∘ R.discBoundary),
      range A.point =
        DrawnPath.lines D.embedding (R.walk (sideRail ht s)) (R.walk (sideRail ht s)).length ∧
      A.point 0 = D.embedding.pt (R.left (sideRail ht s)) ∧
      A.point 1 = D.embedding.pt (R.right (sideRail ht s)) := by
  intro s
  let i := sideRail ht s
  let E := D.embedding
  have hin : i.val = 0 ∨ i.val + 1 = t := by
    unfold i sideRail
    split <;> simp [Nat.sub_add_cancel (show 1 ≤ t by omega)]
  have hlen : 0 < (R.walk i).length := Walk.not_nil_iff_lt_length.mp (fun h => R.advances i h.eq)
  have arc := DrawnPath.isLine_lines E (R.walk i) (R.path i) (R.within i) hlen le_rfl
  rw [Walk.getVert_length] at arc
  obtain ⟨f, hleft, hright⟩ := arc
  let L := DrawnPath.lines E (R.walk i) (R.walk i).length
  let A : PathFan.SideArc (E.pt ∘ R.discBoundary) := {
    point u := (f u).val
    continuous := continuous_subtype_val.comp f.continuous
    injective := fun _ _ he => f.injective (Subtype.ext he)
    norm_eq := by
      intro u
      obtain ⟨j, hj⟩ := mem_iUnion.mp (f u).property
      exact D.long_sides i hin (Or.inr (mem_iUnion.mpr ⟨j, hj⟩))
    interior_off_portals := by
      intro u hlo hhi
      rintro ⟨j, hj⟩
      have hport : R.discBoundary j ∈ R.portals := range_discBoundary ▸ mem_range_self j
      change E.pt (R.discBoundary j) = (f u).val at hj
      have hmem : R.discBoundary j ∈ R.rail i :=
        DrawnPath.vertex_on_lines E (R.walk i) (R.within i) (R.portals_subset_vertices hport)
          (hj.symm ▸ (f u).property)
      have hlast : R.discBoundary j = R.left i ∨ R.discBoundary j = R.right i :=
        hport.elim (fun h => Or.inl (R.rail_leftPortal hmem h)) (fun h => Or.inr (R.rail_rightPortal hmem h))
      rcases hlast with hl | hr
      · rw [hl, ← hleft] at hj
        exact (ne_of_gt hlo) (congrArg (fun z : unitInterval => z.val) (f.injective (Subtype.ext hj.symm)))
      · rw [hr, ← hright] at hj
        exact (ne_of_lt hhi) (congrArg (fun z : unitInterval => z.val) (f.injective (Subtype.ext hj.symm))) }
  refine ⟨A, ?_, hleft, hright⟩
  change range (fun u => (f u).val) = L
  ext z
  exact ⟨fun ⟨u, he⟩ => he ▸ (f u).property, fun hz => ⟨f.symm ⟨z, hz⟩,
    congrArg Subtype.val (f.apply_symm_apply ⟨z, hz⟩)⟩⟩

theorem side_arcs (ht : 2 ≤ t) (D : R.DiscDrawing) :
    ∀ s : Fin 2, ∃ A : PathFan.SideArc (D.embedding.pt ∘ R.discBoundary),
      range A.point =
        DrawnPath.lines D.embedding (R.walk (sideRail ht s)) (R.walk (sideRail ht s)).length :=
  fun s => (side_arcs_with_endpoints ht D s).imp (fun _ h => h.1)

private theorem point_in_disc (D : R.DiscDrawing) (x : R.vertices) : ‖D.embedding.pt x.val‖ ≤ 1 :=
  D.contained (Or.inl ⟨x.val, x.property, rfl⟩)

private theorem line_in_disc (D : R.DiscDrawing) (x y : R.vertices) (h : G.Adj x.val y.val)
    {z : ℂ} (hz : z ∈ D.embedding.line x.val y.val) : ‖z‖ ≤ 1 :=
  D.contained (Or.inr (mem_iUnion.mpr ⟨x.val, mem_iUnion.mpr ⟨x.property,
    mem_iUnion.mpr ⟨y.val, mem_iUnion.mpr ⟨y.property, mem_iUnion.mpr ⟨h, hz⟩⟩⟩⟩⟩))

private theorem is_extreme_ray_point {k : ℕ} {p : Fin k → ℂ} (A : PathFan.SideArc p)
    (v : unitInterval) {z : ℂ} (hz : z ∈ range (A.ray v)) (hn : ‖z‖ ≤ 1) :
    z = A.point v := by
  obtain ⟨s, rfl⟩ := hz
  have hs : s = 0 := by
    by_contra he
    exact (not_lt_of_ge hn) (A.norm_ray_gt_one v s he)
  rw [hs, A.ray_zero]

/-- Add both fans in the exterior collar of the original disc. -/
theorem fan_exterior_drawing [Finite V] (ht : 2 ≤ t) (D : R.DiscDrawing) :
    ∃ (A : Fin 2 → PathFan.SideArc (D.embedding.pt ∘ R.discBoundary))
      (E : HP25.PlaneEmbedding (R.fanAugment ht) univ),
      (∀ x : R.vertices, E.pt (.inl x) = D.embedding.pt x.val) ∧
      (∀ s, E.pt (.inr s) = (A s).tip) ∧
      (∀ x y : R.vertices, E.line (.inl x) (.inl y) = D.embedding.line x.val y.val) ∧
      (∀ x : R.vertices, ∀ s : Fin 2, ∃ v, E.line (.inl x) (.inr s) = range ((A s).ray v)) ∧
      (∀ s, range (A s).point =
        DrawnPath.lines D.embedding (R.walk (sideRail ht s)) (R.walk (sideRail ht s)).length) ∧
      (∀ s, (A s).point 0 = D.embedding.pt (R.left (sideRail ht s)) ∧
        (A s).point 1 = D.embedding.pt (R.right (sideRail ht s))) ∧
      (Pairwise fun s r => Disjoint (range (A s).point) (range (A r).point)) ∧
      ∀ ⦃z⦄, z ∈ E.U →
        ‖z‖ ≤ 1 ∨ ∃ (s : Fin 2) (a b : unitInterval), z = (A s).ray a b := by
  classical
  let Original := D.embedding
  choose A hAd using side_arcs_with_endpoints ht D
  have hA (s : Fin 2) := (hAd s).1
  have separated {s r : Fin 2} (hne : s ≠ r) : Disjoint (range (A s).point) (range (A r).point) := by
    rw [hA, hA]
    exact DrawnPath.lines_disjoint Original _ _ (R.within _) (R.within _)
      (R.disjoint ((sideRail_injective ht).ne hne))
  have onSide (x : R.vertices) (s : Fin 2) (h : x.val ∈ R.rail (sideRail ht s)) :
      ∃ a, (A s).point a = Original.pt x.val := by
    change Original.pt x.val ∈ range (A s).point
    rw [hA]
    exact DrawnPath.pt_mem_lines Original _
      (Walk.not_nil_iff_lt_length.mp (fun hn => R.advances _ hn.eq)) (R.within _) h
  let base (x : R.vertices) (s : Fin 2) : unitInterval :=
    if h : x.val ∈ R.rail (sideRail ht s) then (onSide x s h).choose else 0
  have base_point {x : R.vertices} {s : Fin 2} (h : x.val ∈ R.rail (sideRail ht s)) :
      (A s).point (base x s) = Original.pt x.val := by
    simp only [base, dite_eq_left h]
    exact (onSide x s h).choose_spec
  let P : R.vertices ⊕ Fin 2 → ℂ
    | .inl x => Original.pt x.val
    | .inr s => (A s).tip
  let L : R.vertices ⊕ Fin 2 → R.vertices ⊕ Fin 2 → Set ℂ
    | .inl x, .inl y => Original.line x.val y.val
    | .inl x, .inr s | .inr s, .inl x => range ((A s).ray (base x s))
    | .inr _, .inr _ => ∅
  have hTip (s : Fin 2) : 1 < ‖(A s).tip‖ := (A s).norm_ray_gt_one _ 1 (fun h => one_ne_zero (congrArg (fun z : unitInterval => z.val) h))
  have noTipLine {x y : R.vertices} {s : Fin 2} (h : G.Adj x.val y.val) :
      (A s).tip ∉ Original.line x.val y.val :=
    fun he => (not_lt_of_ge (line_in_disc D x y h he)) (hTip s)
  have ray_disj {s r : Fin 2} (hne : s ≠ r) (a b : unitInterval) :
      Disjoint (range ((A s).ray a)) (range ((A r).ray b)) :=
    (A s).disjoint_rays (A r) (separated hne) a b
  have star_meets {x y : R.vertices} {s : Fin 2} (hx : x.val ∈ R.rail (sideRail ht s))
      (hy : y.val ∈ R.rail (sideRail ht s)) (hne : x ≠ y) {z : ℂ}
      (h₁ : z ∈ range ((A s).ray (base x s))) (h₂ : z ∈ range ((A s).ray (base y s))) :
      z = (A s).tip := by
    obtain ⟨a, rfl⟩ := h₁
    obtain ⟨b, hb⟩ := h₂
    rcases ((A s).ray_eq hb.symm).2 with h | h
    · rw [h, (A s).ray_one]
    · exact (hne (Subtype.ext (Original.injOn x.property y.property
        ((base_point hx).symm.trans (h ▸ base_point hy))))).elim
  have inject : InjOn P univ := by
    intro u _ v _ h
    cases u with
    | inl x =>
      cases v with
      | inl y => exact congrArg Sum.inl (Subtype.ext (Original.injOn x.property y.property h))
      | inr s =>
        change Original.pt x.val = (A s).tip at h
        exact ((not_lt_of_ge (point_in_disc D x)) (h ▸ hTip s)).elim
    | inr s =>
      cases v with
      | inl x =>
        change (A s).tip = Original.pt x.val at h
        exact ((not_lt_of_ge (point_in_disc D x)) (h.symm ▸ hTip s)).elim
      | inr r =>
        by_cases hne : s = r
        · rw [hne]
        · exact (Set.disjoint_left.mp (ray_disj hne 0 0) ⟨1, rfl⟩ ⟨1, h.symm⟩).elim
  have symmL (u v : R.vertices ⊕ Fin 2) : L u v = L v u := by
    cases u <;> cases v
    · exact Original.line_comm _ _
    all_goals rfl
  have line (u v : R.vertices ⊕ Fin 2) (h : (R.fanAugment ht).Adj u v) :
      Surface.IsLineWithEnds (L u v) (P u) (P v) := by
    cases u with
    | inl x =>
      cases v with
      | inl y => exact Original.isLine _ x.property _ y.property h
      | inr s =>
        change Surface.IsLineWithEnds _ (Original.pt x.val) (A s).tip
        rw [← base_point h]
        exact (A s).ray_isLine _
    | inr s =>
      cases v with
      | inl x =>
        have hline := (A s).ray_isLine (base x s)
        rw [base_point h] at hline
        obtain ⟨f, h₀, h₁⟩ := hline
        exact ⟨unitInterval.symmHomeomorph.trans f, by simpa using h₁, by simpa using h₀⟩
      | inr r => exact h.elim
  have avoid (u v : R.vertices ⊕ Fin 2) (h : (R.fanAugment ht).Adj u v)
      (w : R.vertices ⊕ Fin 2) (hw : P w ∈ L u v) : w = u ∨ w = v := by
    have mixed (x : R.vertices) (s : Fin 2) (h : x.val ∈ R.rail (sideRail ht s))
        (w : R.vertices ⊕ Fin 2) (hw : P w ∈ range ((A s).ray (base x s))) :
        w = Sum.inl x ∨ w = Sum.inr s := by
      cases w with
      | inl y =>
        have he := (is_extreme_ray_point _ _ hw (point_in_disc D y)).trans (base_point h)
        exact Or.inl (congrArg Sum.inl (Subtype.ext (Original.injOn y.property x.property he)))
      | inr r =>
        by_cases e : r = s
        · exact Or.inr (congrArg Sum.inr e)
        · exact (Set.disjoint_left.mp (ray_disj e 0 (base x s)) ⟨1, rfl⟩ hw).elim
    cases u with
    | inl x =>
      cases v with
      | inl y =>
        cases w with
        | inl z =>
          rcases Original.avoid _ x.property _ y.property h _ z.property hw with he | he
          · exact Or.inl (congrArg Sum.inl (Subtype.ext he))
          · exact Or.inr (congrArg Sum.inl (Subtype.ext he))
        | inr s => exact (noTipLine h hw).elim
      | inr s => exact mixed x s h w hw
    | inr s =>
      cases v with
      | inl x => exact (mixed x s h w hw).symm
      | inr r => exact h.elim
  have inter (u v u' v' : R.vertices ⊕ Fin 2) (h₁ : (R.fanAugment ht).Adj u v)
      (h₂ : (R.fanAugment ht).Adj u' v') (hne : s(u, v) ≠ s(u', v')) :
      L u v ∩ L u' v' ⊆ P '' ({u, v} ∩ {u', v'}) := by
    have mixed (x y z : R.vertices) (s : Fin 2) (hxy : G.Adj x.val y.val)
        (hz : z.val ∈ R.rail (sideRail ht s)) :
        L (.inl x) (.inl y) ∩ L (.inl z) (.inr s) ⊆ P '' ({.inl x, .inl y} ∩ {.inl z, .inr s}) := by
      rintro a ⟨ha, hb⟩
      have he := (is_extreme_ray_point _ _ hb (line_in_disc D x y hxy ha)).trans (base_point hz)
      change a ∈ Original.line x.val y.val at ha
      rw [he] at ha
      have hz' := avoid (.inl x) (.inl y) hxy (.inl z) ha
      exact ⟨.inl z, ⟨hz'.elim Or.inl (fun h => Or.inr (mem_singleton_iff.mpr h)), Or.inl rfl⟩, he.symm⟩
    have fans (x y : R.vertices) (s r : Fin 2)
        (hx : x.val ∈ R.rail (sideRail ht s)) (hy : y.val ∈ R.rail (sideRail ht r))
        (hne : s(Sum.inl x, Sum.inr s) ≠ s(Sum.inl y, Sum.inr r)) :
        L (.inl x) (.inr s) ∩ L (.inl y) (.inr r) ⊆ P '' ({.inl x, .inr s} ∩ {.inl y, .inr r}) := by
      rintro a ⟨ha, hb⟩
      by_cases hs : s = r
      · subst r
        have hxy : x ≠ y := fun h => hne (h ▸ rfl)
        have he := star_meets hx hy hxy ha hb
        exact ⟨.inr s, ⟨by simp, by simp⟩, he.symm⟩
      · exact (Set.disjoint_left.mp (ray_disj hs (base x s) (base y r)) ha hb).elim
    have old (x y a b : R.vertices) (h₁ : G.Adj x.val y.val) (h₂ : G.Adj a.val b.val)
        (hne : s((Sum.inl x : R.vertices ⊕ Fin 2), Sum.inl y) ≠ s(Sum.inl a, Sum.inl b)) :
        L (.inl x) (.inl y) ∩ L (.inl a) (.inl b) ⊆ P '' ({.inl x, .inl y} ∩ {.inl a, .inl b}) := by
      have hne' : s(x.val, y.val) ≠ s(a.val, b.val) := by
        intro h
        rcases Sym2.eq_iff.mp h with ⟨h, h'⟩ | ⟨h, h'⟩
        · exact hne (Sym2.eq_iff.mpr (Or.inl
            ⟨congrArg Sum.inl (Subtype.ext h), congrArg Sum.inl (Subtype.ext h')⟩))
        · exact hne (Sym2.eq_iff.mpr (Or.inr
            ⟨congrArg Sum.inl (Subtype.ext h), congrArg Sum.inl (Subtype.ext h')⟩))
      rintro z ⟨hz, hz'⟩
      obtain ⟨w, ⟨hw, hw'⟩, he⟩ := Original.inter _ x.property _ y.property _ a.property _ b.property
        h₁ h₂ hne' ⟨hz, hz'⟩
      let w' : R.vertices := ⟨w, hw.elim (fun h => h.symm ▸ x.property)
        (fun h => (mem_singleton_iff.mp h).symm ▸ y.property)⟩
      refine ⟨.inl w', ⟨?_, ?_⟩, he⟩
      · rcases hw with h | h
        · exact Or.inl (congrArg Sum.inl (Subtype.ext h))
        · exact Or.inr (mem_singleton_iff.mpr (congrArg Sum.inl (Subtype.ext (mem_singleton_iff.mp h))))
      · rcases hw' with h | h
        · exact Or.inl (congrArg Sum.inl (Subtype.ext h))
        · exact Or.inr (mem_singleton_iff.mpr (congrArg Sum.inl (Subtype.ext (mem_singleton_iff.mp h))))
    have old_left (x y : R.vertices) (h₁ : G.Adj x.val y.val) (a b : R.vertices ⊕ Fin 2)
        (h₂ : (R.fanAugment ht).Adj a b) (hn : s(Sum.inl x, Sum.inl y) ≠ s(a, b)) :
        L (.inl x) (.inl y) ∩ L a b ⊆ P '' ({.inl x, .inl y} ∩ {a, b}) := by
      cases a with
      | inl z =>
        cases b with
        | inl w => exact old x y z w h₁ h₂ hn
        | inr s => exact mixed x y z s h₁ h₂
      | inr s =>
        cases b with
        | inl z =>
          rw [symmL (.inr s) (.inl z), Set.pair_comm (Sum.inr s : R.vertices ⊕ Fin 2) (Sum.inl z)]
          exact mixed x y z s h₁ h₂
        | inr r => exact h₂.elim
    have fan_left (x : R.vertices) (s : Fin 2) (h₁ : x.val ∈ R.rail (sideRail ht s))
        (a b : R.vertices ⊕ Fin 2) (h₂ : (R.fanAugment ht).Adj a b)
        (hn : s(Sum.inl x, Sum.inr s) ≠ s(a, b)) :
        L (.inl x) (.inr s) ∩ L a b ⊆ P '' ({.inl x, .inr s} ∩ {a, b}) := by
      cases a with
      | inl y =>
        cases b with
        | inl z =>
          rw [Set.inter_comm, Set.inter_comm ({Sum.inl x, Sum.inr s} : Set (R.vertices ⊕ Fin 2))]
          exact mixed y z x s h₂ h₁
        | inr r => exact fans x y s r h₁ h₂ hn
      | inr r =>
        cases b with
        | inl y =>
          rw [symmL (.inr r) (.inl y), Set.pair_comm (Sum.inr r : R.vertices ⊕ Fin 2) (Sum.inl y)]
          exact fans x y s r h₁ h₂ (by rwa [Sym2.eq_swap (a := (Sum.inl y : R.vertices ⊕ Fin 2)) (b := Sum.inr r)])
        | inr r => exact h₂.elim
    cases u with
    | inl x =>
      cases v with
      | inl y => exact old_left x y h₁ u' v' h₂ hne
      | inr s => exact fan_left x s h₁ u' v' h₂ hne
    | inr s =>
      cases v with
      | inl x =>
        rw [symmL (.inr s) (.inl x), Set.pair_comm (Sum.inr s : R.vertices ⊕ Fin 2) (Sum.inl x)]
        exact fan_left x s h₁ u' v' h₂ (by rwa [Sym2.eq_swap (a := (Sum.inl x : R.vertices ⊕ Fin 2)) (b := Sum.inr s)])
      | inr r => exact h₁.elim
  let E : HP25.PlaneEmbedding (R.fanAugment ht) univ := {
    pt := P
    line := L
    finite := toFinite _
    injOn := inject
    line_comm := symmL
    isLine := fun u _ v _ h => line u v h
    inter := fun u _ v _ x _ y _ h₁ h₂ h => inter u v x y h₁ h₂ h
    avoid := fun u _ v _ h w _ hw => avoid u v h w hw }
  refine ⟨A, E, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun x s => ⟨base x s, rfl⟩, hA, fun s => (hAd s).2, fun _ _ h => separated h, ?_⟩
  rintro z (⟨u, _, rfl⟩ | h)
  · cases u with
    | inl x => exact Or.inl (point_in_disc D x)
    | inr s => exact Or.inr ⟨s, 0, 1, rfl⟩
  · obtain ⟨u, h⟩ := mem_iUnion.mp h
    obtain ⟨_, h⟩ := mem_iUnion.mp h
    obtain ⟨v, h⟩ := mem_iUnion.mp h
    obtain ⟨_, h⟩ := mem_iUnion.mp h
    obtain ⟨he, h⟩ := mem_iUnion.mp h
    cases u <;> cases v
    · exact Or.inl (line_in_disc D _ _ he h)
    · obtain ⟨w, rfl⟩ := h
      exact Or.inr ⟨_, _, w, rfl⟩
    · obtain ⟨w, rfl⟩ := h
      exact Or.inr ⟨_, _, w, rfl⟩
    · exact he.elim


/-- Draw both fans and make precisely the original portal vertices and
the two fan vertices lie on the boundary of the resulting unit disc. -/
theorem fan_disc_drawing [Finite V] (ht : 2 ≤ t) (D : R.DiscDrawing) :
    ∃ E : HP25.PlaneEmbedding (R.fanAugment ht) univ,
      (E.U ⊆ {z : ℂ | ‖z‖ ≤ 1}) ∧
      diskBoundaryVertices E = Sum.inl '' (Subtype.val ⁻¹' R.portals) ∪ range Sum.inr := by
  obtain ⟨A, E, hx, htip, _, _, _, _, _, hspace⟩ := fan_exterior_drawing ht D
  let p := D.embedding.pt ∘ R.discBoundary
  let f := PathFan.squeeze p
  have hf : Continuous f := PathFan.squeeze_continuous p
  have hinj : Function.Injective f := PathFan.squeeze_injective p
  let F := AnnulusCleanup.mapEmbedding E hf.continuousOn hinj.injOn (subset_univ E.U)
  have hU : F.U = f '' E.U :=
    AnnulusCleanup.mapEmbedding_U E hf.continuousOn hinj.injOn (subset_univ E.U)
  have hm : range p = D.embedding.pt '' R.portals := by
    rw [show p = D.embedding.pt ∘ R.discBoundary from rfl, Set.range_comp, range_discBoundary]
  refine ⟨F, ?_, ?_⟩
  · rw [hU]
    rintro _ ⟨z, hz, rfl⟩
    rcases hspace hz with h | ⟨s, v, i, rfl⟩
    · exact (PathFan.squeeze_norm_le p z).trans h
    · exact PathFan.squeeze_ray_le (A s) v i
  · ext x
    cases x with
    | inr s =>
      have hleft : Sum.inr s ∈ diskBoundaryVertices F := by
        change ‖f (E.pt (.inr s))‖ = 1
        rw [htip]
        exact PathFan.squeeze_tip_norm (A s)
      exact iff_of_true hleft (Or.inr ⟨s, rfl⟩)
    | inl x =>
      have hleft : Sum.inl x ∈ diskBoundaryVertices F ↔ x.val ∈ R.portals := by
        change ‖f (E.pt (.inl x))‖ = 1 ↔ _
        rw [hx, PathFan.squeeze_at_disk_boundary p (point_in_disc D x)]
        constructor
        · rintro ⟨_, h⟩
          rw [hm] at h
          obtain ⟨y, hy, he⟩ := h
          exact (D.embedding.injOn (R.portals_subset_vertices hy) x.property he) ▸ hy
        · intro h
          have hy : D.embedding.pt x.val ∈ range p := hm.symm ▸ ⟨x.val, h, rfl⟩
          obtain ⟨j, hj⟩ := hy
          exact ⟨hj ▸ norm_of_clockwise D.boundary_order zero_le_one j, ⟨j, hj⟩⟩
      rw [hleft]
      constructor
      · intro h
        exact Or.inl ⟨x, h, rfl⟩
      · rintro (⟨y, hy, he⟩ | ⟨s, he⟩)
        · exact (Sum.inl.inj he) ▸ hy
        · cases he

theorem fan_boundary_ncard [Finite V] {ht : 2 ≤ t}
    (E : HP25.PlaneEmbedding (R.fanAugment ht) univ)
    (h : diskBoundaryVertices E = Sum.inl '' (Subtype.val ⁻¹' R.portals) ∪ range Sum.inr) :
    (diskBoundaryVertices E).ncard = 2 * t + 2 := by
  have hd : Disjoint (Sum.inl '' (Subtype.val ⁻¹' R.portals))
      (range (Sum.inr : Fin 2 → R.vertices ⊕ Fin 2)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, _, rfl⟩ ⟨s, h⟩
    cases h
  have hr : (range (Sum.inr : Fin 2 → R.vertices ⊕ Fin 2)).ncard = 2 := by
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  have hl : (Subtype.val ⁻¹' R.portals : Set R.vertices).ncard = R.portals.ncard := by
    rw [← ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, R.portals_subset_vertices hx⟩, hx, rfl⟩
  rw [h, ncard_union_eq hd, hr, ncard_image_of_injective _ Sum.inl_injective, hl, R.ncard_portals]

/-- The two actual fans give the degree-five marking step of a path block.
The sole numerical premise counts vertices of the unaugmented block. -/
theorem mark_from_disc_block [Finite V] (ht : 2 ≤ t) (input : KNTWbdtw_7_3)
    (hconn : IsSevenConnected G) (S : Set V)
    (closed : ∀ ⦃x y⦄, x ∈ R.vertices → x ∉ R.portals → G.Adj x y →
      y ∈ R.vertices ∪ S)
    (D : R.DiscDrawing)
    (hlarge : (2 * t + 2) ^ 2 + 3 * (2 * t + 2) < 2 * (R.vertices.ncard + 2) + 2) :
    ∃ x ∈ R.vertices, x ∉ R.portals ∧
      (((∀ s, x ∉ R.rail (sideRail ht s)) ∧ 2 ≤ (G.neighborSet x ∩ S).ncard) ∨
        ∃ s, x ∈ R.rail (sideRail ht s) ∧ 3 ≤ (G.neighborSet x ∩ S).ncard) := by
  obtain ⟨E, hE, hb⟩ := fan_disc_drawing ht D
  have hcard := fan_boundary_ncard E hb
  have horder : order (R.vertices ⊕ Fin 2) = R.vertices.ncard + 2 := by
    rw [order, Nat.card_sum, Nat.card_coe_set_eq, Nat.card_fin]
  apply R.exists_low_degree_mark ht input hconn S (fun {_ _} h₁ h₂ h₃ => closed h₁ h₂ h₃) E hE
    (fun x hx => hb.symm ▸ Or.inl ⟨x, hx, rfl⟩) (fun s => hb.symm ▸ Or.inr ⟨s, rfl⟩)
  · rw [hcard]
    omega
  · simpa only [hcard, horder] using hlarge

end SectionRailBoundary

end Paper2
