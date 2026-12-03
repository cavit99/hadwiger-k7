module

public import Paper2.ClawExterior

/-! Adjoin a common exterior neighbour to the cofacial rails of an
isolated claw page. -/

@[expose] public section

namespace Paper2

open Set SimpleGraph GraphMinor Topology

namespace ClawDrawing

/-- A finite set of circle points fits on one proper arc. Choose a
small complementary gap ending at some circle point. -/
theorem finite_set_on_circle_arc {S : Set ℂ} (hf : S.Finite) (hs : S ⊆ Metric.sphere 0 1) :
    ∃ A : PathFan.SideArc (fun i : Fin 0 => Fin.elim0 i), S ⊆ range A.point := by
  obtain ⟨circle⟩ := Surface.oArc_sphere
  have h₁ : (1 : ℂ) ∈ Metric.sphere 0 1 := by simp
  have h₂ : (-1 : ℂ) ∈ Metric.sphere 0 1 := by simp
  obtain ⟨a, _, ha, _, _, _, _, _, hu, _⟩ :=
    Surface.exists_two_arcs circle h₁ h₂ (by norm_num)
  have haIn : range a ⊆ Metric.sphere 0 1 := fun _ h => hu ▸ Or.inl h
  have openGap : IsOpen (a ⁻¹' (S \ {a 0})ᶜ) := (hf.sdiff.isClosed.isOpen_compl).preimage ha.1
  obtain ⟨ε,hε,hgap⟩ := Metric.isOpen_iff.mp openGap 0 (by simp)
  let d := min (ε / 2) 1
  have hd : 0 < d := lt_min (by linarith) zero_lt_one
  have hdε : d < ε := (min_le_left _ _).trans_lt (by linarith)
  have hd1 : d ≤ 1 := min_le_right _ _
  let scale (t : unitInterval) : unitInterval :=
    ⟨d * t.val, mul_nonneg hd.le t.property.1,
      (mul_le_mul_of_nonneg_left t.property.2 hd.le).trans (by simpa using hd1)⟩
  let c := a ∘ scale
  have hc : Surface.IsArcMap c := by
    refine ⟨ha.1.comp (Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _), ?_⟩
    intro u v h
    have eq : d * u.val = d * v.val := congrArg Subtype.val (ha.2 h)
    exact Subtype.ext ((mul_right_inj' hd.ne').mp eq)
  have cIn : range c ⊆ Metric.sphere 0 1 := by
    rintro _ ⟨t,rfl⟩
    exact haIn ⟨scale t,rfl⟩
  have c₀ : c 0 = a 0 := by
    change a (scale 0) = a 0
    congr 1
    exact Subtype.ext (mul_zero d)
  have gap {t : unitInterval} (ht : t ≠ 0) : c t ∉ S := by
    have hball : scale t ∈ Metric.ball (0 : unitInterval) ε := by
      change dist (d * t.val) (0 : ℝ) < ε
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hd.le t.property.1)]
      exact (mul_le_mul_of_nonneg_left t.property.2 hd.le).trans_lt (by simpa using hdε)
    have h := hgap hball
    change c t ∉ S \ {a 0} at h
    exact fun hs => h ⟨hs, fun he => ht (hc.2 ((mem_singleton_iff.mp he).trans c₀.symm))⟩
  obtain ⟨b,hb,hb₀,_,hunion,_⟩ := Surface.exists_other_arc circle hc cIn
  let B : PathFan.SideArc (fun i : Fin 0 => Fin.elim0 i) :=
    ⟨b, hb.1, hb.2, fun t => mem_sphere_zero_iff_norm.mp (hunion ▸ Or.inr ⟨t,rfl⟩),
      fun _ _ _ ⟨k,_⟩ => Fin.elim0 k⟩
  refine ⟨B, ?_⟩
  intro z hz
  rcases hunion.symm ▸ hs hz with ⟨t,rfl⟩ | h
  · by_cases ht : t = 0
    · exact ⟨0, hb₀.trans (congrArg c ht.symm)⟩
    · exact (gap ht hz).elim
  · exact h

/-- An exterior fan can be drawn over any finite set on the unit circle. -/
theorem planar_exterior_fan {W : Type} [Finite W] {J : SimpleGraph W}
    (E : HP25.PlaneEmbedding J univ) (hDisc : E.U ⊆ {z | ‖z‖ ≤ 1})
    (ends : Set W) (hends : ∀ x ∈ ends, ‖E.pt x‖ = 1) :
    IsPlanar (ClawAugmentation.exteriorFan J ends) := by
  classical
  obtain ⟨A, hA⟩ := finite_set_on_circle_arc ((Set.toFinite ends).image E.pt)
    (by rintro _ ⟨x,hx,rfl⟩; exact mem_sphere_zero_iff_norm.mpr (hends x hx))
  let base (x : W) : unitInterval :=
    if h : x ∈ ends then (hA (mem_image_of_mem E.pt h)).choose else 0
  have base_point {x : W} (h : x ∈ ends) : A.point (base x) = E.pt x := by
    simp only [base, dite_eq_left h]
    exact (hA (mem_image_of_mem E.pt h)).choose_spec
  let apex : W ⊕ Unit := .inr ()
  let P : W ⊕ Unit → ℂ
    | .inl x => E.pt x
    | .inr _ => A.tip
  let L : W ⊕ Unit → W ⊕ Unit → Set ℂ
    | .inl x, .inl y => E.line x y
    | .inl x, .inr _ | .inr _, .inl x => range (A.ray (base x))
    | .inr _, .inr _ => ∅
  let H := ClawAugmentation.exteriorFan J ends
  have tip : 1 < ‖A.tip‖ := A.norm_ray_gt_one 0 1 (by simp)
  have point_in (x : W) : ‖E.pt x‖ ≤ 1 := hDisc (point_in_drawing E trivial)
  have line_in {x y : W} (h : J.Adj x y) {z : ℂ} (hz : z ∈ E.line x y) : ‖z‖ ≤ 1 :=
    hDisc (line_in_drawing E trivial trivial h hz)
  have ray_base {x : W} {z : ℂ} (h : x ∈ ends) (hz : z ∈ range (A.ray (base x)))
      (hz' : ‖z‖ ≤ 1) : z = E.pt x := by
    obtain ⟨t,rfl⟩ := hz
    have ht : t = 0 := by
      by_contra ht
      exact (not_lt_of_ge hz') (A.norm_ray_gt_one _ _ ht)
    rw [ht, A.ray_zero, base_point h]
  have inject : InjOn P univ := by
    rintro (x | x) _ (y | y) _ h
    · exact congrArg Sum.inl (E.injOn trivial trivial h)
    · change E.pt x = A.tip at h
      exact ((not_lt_of_ge (point_in x)) (h ▸ tip)).elim
    · change A.tip = E.pt y at h
      exact ((not_lt_of_ge (point_in y)) (h.symm ▸ tip)).elim
    · cases x; cases y; rfl
  have symmL (u v : W ⊕ Unit) : L u v = L v u := by
    cases u <;> cases v
    · exact E.line_comm _ _
    all_goals rfl
  have line (u v : W ⊕ Unit) (h : H.Adj u v) : Surface.IsLineWithEnds (L u v) (P u) (P v) := by
    cases u with
    | inl x =>
      cases v with
      | inl y => exact E.isLine _ trivial _ trivial h
      | inr _ =>
        have hline := A.ray_isLine (base x)
        rw [base_point h] at hline
        exact hline
    | inr _ =>
      cases v with
      | inl x =>
        have hline := A.ray_isLine (base x)
        rw [base_point h] at hline
        obtain ⟨g,g₀,g₁⟩ := hline
        exact ⟨unitInterval.symmHomeomorph.trans g, by simpa using g₁, by simpa using g₀⟩
      | inr _ => exact h.elim
  have mixed_avoid (x : W) (hx : x ∈ ends) (w : W ⊕ Unit)
      (hw : P w ∈ range (A.ray (base x))) : w = .inl x ∨ w = apex := by
    cases w with
    | inl y => exact Or.inl (congrArg Sum.inl (E.injOn trivial trivial (ray_base hx hw (point_in y))))
    | inr u => cases u; exact Or.inr rfl
  have avoid (u v : W ⊕ Unit) (h : H.Adj u v) (w : W ⊕ Unit)
      (hw : P w ∈ L u v) : w = u ∨ w = v := by
    cases u with
    | inl x =>
      cases v with
      | inl y =>
        cases w with
        | inl z =>
          exact Or.imp (congrArg Sum.inl) (congrArg Sum.inl)
            (E.avoid _ trivial _ trivial h _ trivial hw)
        | inr a => exact ((not_lt_of_ge (line_in h hw)) tip).elim
      | inr a => cases a; exact mixed_avoid x h w hw
    | inr a =>
      cases a
      cases v with
      | inl x => exact (mixed_avoid x h w hw).symm
      | inr _ => exact h.elim
  have mixed (x y z : W) (hxy : J.Adj x y) (hz : z ∈ ends) :
      L (.inl x) (.inl y) ∩ L (.inl z) apex ⊆ P '' ({.inl x,.inl y} ∩ {.inl z,apex}) := by
    rintro t ⟨ht,ht'⟩
    have he := ray_base hz ht' (line_in hxy ht)
    have hn := avoid (.inl x) (.inl y) hxy (.inl z)
      (show E.pt z ∈ E.line x y from he ▸ ht)
    exact ⟨.inl z, ⟨hn.imp id mem_singleton_iff.mpr, Or.inl rfl⟩, he.symm⟩
  have old (x y u v : W) (hx : J.Adj x y) (hy : J.Adj u v)
      (hne : s((Sum.inl x : W ⊕ Unit),.inl y) ≠ s(.inl u,.inl v)) :
      L (.inl x) (.inl y) ∩ L (.inl u) (.inl v) ⊆ P '' ({.inl x,.inl y} ∩ {.inl u,.inl v}) := by
    rintro t ⟨ht,ht'⟩
    have ne : s(x,y) ≠ s(u,v) := fun h => hne (congrArg (Sym2.map Sum.inl) h)
    obtain ⟨z, ⟨hz,hz'⟩, he⟩ := E.inter _ trivial _ trivial _ trivial _ trivial hx hy ne ⟨ht,ht'⟩
    exact ⟨.inl z, ⟨hz.imp (congrArg Sum.inl) (by simp), hz'.imp (congrArg Sum.inl) (by simp)⟩, he⟩
  have fans (x y : W) (hx : x ∈ ends) (hy : y ∈ ends) (hxy : x ≠ y) :
      L (.inl x) apex ∩ L (.inl y) apex ⊆ P '' ({.inl x,apex} ∩ {.inl y,apex}) := by
    rintro z ⟨⟨u,rfl⟩,v,h⟩
    rcases (A.ray_eq h.symm).2 with he | he
    · exact ⟨apex, ⟨Or.inr rfl, Or.inr rfl⟩, by simp [P,apex,he,A.ray_one]⟩
    · exact (hxy (E.injOn trivial trivial ((base_point hx).symm.trans (he ▸ base_point hy)))).elim
  have old_left (x y : W) (hx : J.Adj x y) (u v : W ⊕ Unit) (h : H.Adj u v)
      (hne : s((Sum.inl x : W ⊕ Unit),.inl y) ≠ s(u,v)) :
      L (.inl x) (.inl y) ∩ L u v ⊆ P '' ({.inl x,.inl y} ∩ {u,v}) := by
    cases u with
    | inl u =>
      cases v with
      | inl v => exact old x y u v hx h hne
      | inr v => cases v; exact mixed x y u hx h
    | inr u =>
      cases u
      cases v with
      | inl v =>
        rw [symmL (.inr ()) (.inl v), Set.pair_comm (Sum.inr () : W ⊕ Unit) (Sum.inl v)]
        exact mixed x y v hx h
      | inr v => exact h.elim
  have fan_left (x : W) (hx : x ∈ ends) (u v : W ⊕ Unit) (h : H.Adj u v)
      (hne : s(Sum.inl x,apex) ≠ s(u,v)) :
      L (.inl x) apex ∩ L u v ⊆ P '' ({.inl x,apex} ∩ {u,v}) := by
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        rw [Set.inter_comm, Set.inter_comm ({Sum.inl x, apex} : Set (W ⊕ Unit))]
        exact mixed u v x h hx
      | inr v =>
        cases v
        exact fans x u hx h (fun he => hne (he ▸ rfl))
    | inr u =>
      cases u
      cases v with
      | inl v =>
        rw [symmL (.inr ()) (.inl v), Set.pair_comm (Sum.inr () : W ⊕ Unit) (Sum.inl v)]
        exact fans x v hx h (fun he => hne (he ▸ Sym2.eq_swap))
      | inr v => exact h.elim
  have inter (u v x y : W ⊕ Unit) (h : H.Adj u v) (h' : H.Adj x y)
      (hne : s(u,v) ≠ s(x,y)) : L u v ∩ L x y ⊆ P '' ({u,v} ∩ {x,y}) := by
    cases u with
    | inl u =>
      cases v with
      | inl v => exact old_left u v h x y h' hne
      | inr v => cases v; exact fan_left u h x y h' hne
    | inr u =>
      cases u
      cases v with
      | inl v =>
        rw [symmL (.inr ()) (.inl v), Set.pair_comm (Sum.inr () : W ⊕ Unit) (Sum.inl v)]
        exact fan_left v h x y h' (fun he => hne (Sym2.eq_swap.trans he))
      | inr _ => exact h.elim
  exact ⟨{
    pt := P
    line := L
    finite := Set.toFinite _
    injOn := inject
    line_comm := symmL
    isLine := fun _ _ _ _ h => line _ _ h
    inter := fun _ _ _ _ _ _ _ _ h h' ne => inter _ _ _ _ h h' ne
    avoid := fun _ _ _ _ h _ _ hw => avoid _ _ h _ hw }⟩

end ClawDrawing

namespace IsolatedRailClaw

variable {V : Type} {G : SimpleGraph V} {q n m : ℕ}
variable {D : RailDecomp G q (n + 1)} {a b : Fin (n + 1)} {hab : a < b}
variable (C : IsolatedRailClaw D hab)

theorem pageFan_planar [Finite V] (i : Fin 3) (f : Fin m ↪ V) (hm : 0 < m)
    (draw : (C.augmentedBoundary i f hm).DiscDrawing)
    (stable : C.hostBoundary.inducedLinkage.StableBridges) : IsPlanar (C.pageFan i) := by
  obtain ⟨E, hDisc, hboundary⟩ := C.real_page_disc i f hm draw stable
  let lift : HP25.PlaneEmbedding (G.induce (C.page i)) univ := {
    pt := E.pt ∘ Subtype.val
    line := fun u v => E.line u.val v.val
    finite := Set.toFinite _
    injOn := fun x _ y _ he => Subtype.ext (E.injOn x.property y.property he)
    line_comm := fun u v => E.line_comm u.val v.val
    isLine := fun u _ v _ h => E.isLine u.val u.property v.val v.property h
    inter := by
      intro u _ v _ x _ y _ h h' ne z hz
      have hne : s(u.val,v.val) ≠ s(x.val,y.val) :=
        fun h => ne (Sym2.map.injective Subtype.val_injective h)
      obtain ⟨w, ⟨hw, hw'⟩, he⟩ :=
        E.inter u.val u.property v.val v.property x.val x.property y.val y.property h h' hne hz
      have hmem : (w : V) ∈ C.page i :=
        hw.elim (fun h => h.symm ▸ u.property) (fun h => (mem_singleton_iff.mp h).symm ▸ v.property)
      refine ⟨⟨w,hmem⟩, ?_, he⟩
      exact ⟨hw.imp Subtype.ext (fun h => mem_singleton_iff.mpr (Subtype.ext (mem_singleton_iff.mp h))),
        hw'.imp Subtype.ext (fun h => mem_singleton_iff.mpr (Subtype.ext (mem_singleton_iff.mp h)))⟩
    avoid := fun u _ v _ h w _ hw =>
      (E.avoid u.val u.property v.val v.property h w.val w.property hw).imp Subtype.ext Subtype.ext }
  have hLift : lift.U ⊆ E.U := by
    rintro z (⟨u,hu,rfl⟩ | h)
    · exact ClawDrawing.point_in_drawing E u.property
    · obtain ⟨u, hu⟩ := mem_iUnion.mp h
      obtain ⟨_, hu⟩ := mem_iUnion.mp hu
      obtain ⟨v, hv⟩ := mem_iUnion.mp hu
      obtain ⟨_, hv⟩ := mem_iUnion.mp hv
      obtain ⟨e, hz⟩ := mem_iUnion.mp hv
      exact ClawDrawing.line_in_drawing E u.property v.property e hz
  exact ClawDrawing.planar_exterior_fan lift (hLift.trans hDisc) _
    (fun v hv => hboundary v.val hv)

/-- The isolated four-rail claw contradicts the page counts once the
host twists and tunnels are excluded. Every page is drawn from the
actual rail decomposition using KNTW's disc lemma. -/
theorem no_long_claw [Finite V] (ext : BoundedTwExternalInputs) (bipartiteEuler : BipartiteEulerBound)
    (hG : IsSevenConnected G) (hD : D.Homogeneous) (hlen : a.val + 7 ≤ b.val)
    (stable : C.hostBoundary.inducedLinkage.StableBridges)
    (adjacent : ∀ j : Fin 3, D.BridgeAdjacent hab.le (C.label 0) (C.label j.succ))
    (noTwist : ∀ (i : Fin 3) (P Q : C.hostBoundary.RailPath 0 i.succ),
      Disjoint (walkVertices P.walk) (walkVertices Q.walk) →
      C.hostBoundary.Before 0 P.start Q.start → C.hostBoundary.Before i.succ Q.finish P.finish → False)
    (noTunnel : ∀ i j : Fin 3, i ≠ j →
      ¬ C.hostBoundary.HasTunnel (clawTunnelOrder j i)) : False := by
  apply C.no_long_claw_of_planar_fans ext bipartiteEuler hG hD hlen stable
  intro i
  let j := i + 1
  have ne : i ≠ j := by
    dsimp [j]
    fin_cases i <;> decide
  obtain ⟨m, f, hm, hmarks, horder⟩ :=
    C.exists_ordered_marks i (C.marks_nonempty_of_bridge ne (adjacent j))
  obtain ⟨E⟩ := C.draw_page i f hm ext.KNTWbdtw_2_3 hG hmarks (fun {j k} h => horder h)
    stable (noTwist i) (noTunnel i)
  exact C.pageFan_planar i f hm E stable

end IsolatedRailClaw

end Paper2
