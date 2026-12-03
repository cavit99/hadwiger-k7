module

public import Paper2.ClawAugmentation

/-! The drawing alternatives for the augmented page of an isolated claw. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set SectionRailBoundary ClawAugmentation

variable {V : Type} {G : SimpleGraph V} {m q n : ℕ}
variable {D : RailDecomp G q (n + 1)} {a b : Fin (n + 1)} {hab : a < b}

namespace SectionRailBoundary.RailPath

variable {W : Type} {H : SimpleGraph W} {k : ℕ} {R : SectionRailBoundary H k}
variable {i j : Fin k}

/-- Reversing a rail path exchanges its end rails. -/
def reversed (P : (R).RailPath i j) : (R).RailPath j i where
  start := P.finish
  finish := P.start
  walk := P.walk.reverse
  path := P.path.reverse
  nontrivial := P.nontrivial.symm
  start_rail := P.finish_rail
  finish_rail := P.start_rail
  in_section := by
    intro x hx
    exact P.in_section (by simpa [walkVertices, Walk.support_reverse] using hx)
  off_rails := by
    intro x hx h₁ h₂
    exact P.off_rails (by simpa [walkVertices, Walk.support_reverse] using hx) h₂ h₁

end SectionRailBoundary.RailPath

namespace IsolatedRailClaw

variable (C : IsolatedRailClaw D hab) (i : Fin 3) (f : Fin m ↪ V)
variable (hm : 0 < m)

local notation "R" => C.augmentedBoundary i f hm

/-- Every neighbour of a dummy vertex belongs to one of the three
specified rails. -/
theorem dummy_neighbour_on_rails (hmarks : range f = C.marks i)
    {d : Fin (m + 1)} {x : V ⊕ Fin (m + 1)} (h : (graph G f).Adj (.inr d) x) :
    x ∈ (R).rails := by
  cases x with
  | inl x =>
    obtain ⟨u, rfl, _⟩ := h
    exact (R).rail_subset_rails 1 ((C.augmentedPage i f hm hmarks).mark_on_spine u)
  | inr d' =>
    apply (R).rail_subset_rails 0
    change Sum.inr d' ∈ walkVertices (dummyWalk G f m le_rfl)
    rw [dummyWalk_vertices]
    exact mem_range_self d'

/-- A rail path leaving the dummy rail has one edge. Its other end
is either the next dummy vertex or the real spine mark of a spoke. -/
theorem path_from_dummy (hmarks : range f = C.marks i) {j : Fin 3} (P : (R).RailPath 0 j) :
    P.walk.length = 1 := by
  have hstart := P.start_rail
  change P.start ∈ walkVertices (dummyWalk G f m le_rfl) at hstart
  rw [dummyWalk_vertices] at hstart
  obtain ⟨d, hd⟩ := hstart
  have hp : 0 < P.walk.length :=
    Walk.not_nil_iff_lt_length.mp (fun h => P.nontrivial h.eq)
  by_contra hn
  have hl : 1 < P.walk.length := by omega
  have he : (graph G f).Adj (.inr d) (P.walk.getVert 1) := by
    simpa only [Walk.getVert_zero, hd] using P.walk.adj_getVert_succ (i := 0) hp
  have hoff := P.off_rails (P.walk.getVert_mem_support 1)
    (fun h => by have := (P.path.getVert_eq_start_iff hl.le).mp h; omega)
    (fun h => by have := (P.path.getVert_eq_end_iff hl.le).mp h; omega)
  exact hoff (C.dummy_neighbour_on_rails i f hm hmarks he)

theorem spoke_of_path (hmarks : range f = C.marks i) (P : (R).RailPath 0 1) :
    ∃ (d : Fin (m + 1)) (u : Fin m),
      P.start = .inr d ∧ P.finish = .inl (f u) ∧ (d = u.castSucc ∨ d = u.succ) := by
  obtain ⟨d, hd⟩ := (show P.start ∈ range Sum.inr from
    (dummyWalk_vertices G f) ▸ P.start_rail)
  obtain ⟨x, hx, he⟩ := C.augmented_spine i f hm ▸ P.finish_rail
  have e : (graph G f).Adj (.inr d) (.inl x) := by
    rw [hd, he]
    exact Walk.adj_of_length_eq_one (C.path_from_dummy i f hm hmarks P)
  obtain ⟨u, rfl, hu⟩ := e
  exact ⟨d, u, hd.symm, he.symm, hu⟩

/-- The dummy rail has no jump to the leaf. -/
theorem augmented_no_jump (hmarks : range f = C.marks i) : ¬ (R).HasJump railLinearNext := by
  have impossible (P : (R).RailPath 0 2) : False := by
    obtain ⟨d, hd⟩ := (show P.start ∈ range Sum.inr from
      (dummyWalk_vertices G f) ▸ P.start_rail)
    obtain ⟨x, hx, he⟩ := C.augmented_leaf i f hm ▸ P.finish_rail
    have e : (graph G f).Adj (.inr d) (.inl x) := by
      rw [hd, he]
      exact Walk.adj_of_length_eq_one (C.path_from_dummy i f hm hmarks P)
    obtain ⟨u, hu, _⟩ := e
    have hr := (C.augmentedPage i f hm hmarks).mark_on_spine u
    exact Set.disjoint_left.mp ((R).disjoint (show (1 : Fin 3) ≠ 2 by decide))
      (he ▸ congrArg Sum.inl hu ▸ hr) P.finish_rail
  rintro ⟨j, k, hjk, hj, hk, ⟨P⟩⟩
  fin_cases j <;> fin_cases k <;>
    first | contradiction | exact impossible P.reversed

theorem dummy_before {c d : Fin (m + 1)} (h : (R).Before 0 (.inr c) (.inr d)) : c < d := by
  obtain ⟨u, v, huv, hv, huc, hvd⟩ := h
  change v ≤ (dummyWalk G f m le_rfl).length at hv
  rw [dummyWalk_length] at hv
  have hcu := Sum.inr_injective ((dummyWalk_getVert G f m le_rfl u (huv.le.trans hv)).symm.trans huc)
  have hdv := Sum.inr_injective ((dummyWalk_getVert G f m le_rfl v hv).symm.trans hvd)
  exact hcu ▸ hdv ▸ huv

private theorem before_asymm {W : Type} {H : SimpleGraph W} {k : ℕ}
    (S : SectionRailBoundary H k) {j : Fin k} {x y : W}
    (h₁ : S.Before j x y) (h₂ : S.Before j y x) : False := by
  obtain ⟨u, v, huv, hv, hu', hv'⟩ := h₁
  obtain ⟨r, s, hrs, hs, hr', hs'⟩ := h₂
  have he₁ := (S.path j).getVert_injOn (huv.le.trans hv) hs (hu'.trans hs'.symm)
  have he₂ := (S.path j).getVert_injOn hv (hrs.le.trans hs) (hv'.trans hr'.symm)
  omega

/-- Two dummy spokes cannot reverse the order of their real spine
marks. The marks were listed in order along the spine. -/
theorem augmented_no_dummy_twist (hmarks : range f = C.marks i)
    (horder : ∀ ⦃j k : Fin m⦄, j < k → (R).Before 1 (.inl (f j)) (.inl (f k)))
    (P Q : (R).RailPath 0 1) (hd : Disjoint (walkVertices P.walk) (walkVertices Q.walk))
    (h₀ : (R).Before 0 P.start Q.start) (h₁ : (R).Before 1 Q.finish P.finish) : False := by
  obtain ⟨d, t, pd, pt, dt⟩ := C.spoke_of_path i f hm hmarks P
  obtain ⟨e, u, qe, qu, eu⟩ := C.spoke_of_path i f hm hmarks Q
  have hde := C.dummy_before i f hm (pd ▸ qe ▸ h₀)
  have htu : t ≠ u := by
    intro e
    have hf : P.finish = Q.finish := pt.trans (e ▸ qu.symm)
    exact Set.disjoint_left.mp hd P.walk.end_mem_support (hf.symm ▸ Q.walk.end_mem_support)
  have hlt : t < u := by
    change d.val < e.val at hde
    have ht : t.val ≠ u.val := fun h => htu (Fin.ext h)
    change t.val < u.val
    rcases dt with rfl | rfl <;> rcases eu with rfl | rfl <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at hde <;> omega
  exact before_asymm R (horder hlt) (pt ▸ qu ▸ h₁)

theorem augmented_real_rail (j : Fin 2) :
    (R).rail j.succ = Sum.inl '' C.hostBoundary.rail (realIndex i j) :=
  real_walk_vertices G f (D.route hab.le (C.realLabel i j))

theorem real_before (j : Fin 2) {x y : V} (h : (R).Before j.succ (.inl x) (.inl y)) :
    C.hostBoundary.Before (realIndex i j) x y := by
  obtain ⟨r, s, hrs, hs, hx, hy⟩ := h
  let p := D.route hab.le (C.realLabel i j)
  change s ≤ (p.map (realHom G f)).length at hs
  change (p.map (realHom G f)).getVert r = Sum.inl x at hx
  change (p.map (realHom G f)).getVert s = Sum.inl y at hy
  rw [Walk.length_map] at hs
  rw [Walk.getVert_map] at hx hy
  exact ⟨r, s, hrs, hs, Sum.inl_injective hx, Sum.inl_injective hy⟩

/-- Every path between the two real rails of an augmented page
projects to the same path in the four-rail host carrier. -/
theorem host_path_of_augmented {j k : Fin 2} (P : (R).RailPath j.succ k.succ) :
    ∃ Q : C.hostBoundary.RailPath (realIndex i j) (realIndex i k),
      Sum.inl Q.start = P.start ∧ Sum.inl Q.finish = P.finish ∧
      walkVertices P.walk = Sum.inl '' walkVertices Q.walk := by
  obtain ⟨x, hx, he⟩ := C.augmented_real_rail i f hm j ▸ P.start_rail
  obtain ⟨y, hy, hf⟩ := C.augmented_real_rail i f hm k ▸ P.finish_rail
  have he' : P.start = Sum.inl x := he.symm
  have hf' : P.finish = Sum.inl y := hf.symm
  let p := P.walk.copy he' hf'
  have verts : walkVertices p = walkVertices P.walk := by simp [walkVertices, p, Walk.support_copy]
  have real : walkVertices p ⊆ range Sum.inl := by
    rw [verts]
    rintro (z | d) hz
    · exact mem_range_self z
    · have hd : Sum.inr d ∈ (R).rail 0 := by
        change Sum.inr d ∈ walkVertices (dummyWalk G f m le_rfl)
        rw [dummyWalk_vertices]
        exact mem_range_self d
      exact (P.off_rails hz (by simp [he']) (by simp [hf'])
        ((R).rail_subset_rails 0 hd)).elim
  obtain ⟨w, hw, wsupp⟩ := real_path G f p
    (by simpa only [p, Walk.isPath_def, Walk.support_copy] using P.path.support_nodup) real
  have image : walkVertices P.walk = Sum.inl '' walkVertices w := verts ▸ wsupp
  have within {z : V} (hz : z ∈ walkVertices w) : z ∈ C.page i :=
    (C.real_mem_augmentedBoundary i f hm).mp (P.in_section (image.symm ▸ mem_image_of_mem _ hz))
  refine ⟨⟨x, y, w, hw, fun h => P.nontrivial (he' ▸ hf' ▸ congrArg Sum.inl h), hx, hy,
    fun _ hz => C.page_subset_carrier i (within hz), ?_⟩, he, hf, image⟩
  intro z hz hzx hzy hrail
  have hslab : z ∈ D.slabRails hab.le := by
    obtain ⟨r, hr⟩ := mem_iUnion.mp hrail
    exact mem_iUnion.mpr ⟨C.label r, hr⟩
  have hreal : ∃ l : Fin 2, z ∈ C.hostBoundary.rail (realIndex i l) := by
    rcases within hz with (hs | hl) | ho
    · exact ⟨0, hs⟩
    · exact ⟨1, hl⟩
    · obtain ⟨B, hB⟩ := mem_iUnion.mp ho
      obtain ⟨_, v, _, rfl⟩ := mem_iUnion.mp hB
      exact (v.property.2 hslab).elim
  obtain ⟨l, hl⟩ := hreal
  have hl' : Sum.inl z ∈ (R).rail l.succ := (C.augmented_real_rail i f hm l).symm ▸ mem_image_of_mem _ hl
  exact P.off_rails (image.symm ▸ mem_image_of_mem _ hz)
    (fun h => hzx (Sum.inl_injective (h.trans he')))
    (fun h => hzy (Sum.inl_injective (h.trans hf'))) ((R).rail_subset_rails _ hl')

theorem augmented_no_real_twist
    (noRealTwist : ∀ P Q : C.hostBoundary.RailPath 0 i.succ,
      Disjoint (walkVertices P.walk) (walkVertices Q.walk) →
      C.hostBoundary.Before 0 P.start Q.start → C.hostBoundary.Before i.succ Q.finish P.finish → False)
    (P Q : (R).RailPath 1 2) (hd : Disjoint (walkVertices P.walk) (walkVertices Q.walk))
    (h₁ : (R).Before 1 P.start Q.start) (h₂ : (R).Before 2 Q.finish P.finish) : False := by
  obtain ⟨P', p₁, p₂, pset⟩ := C.host_path_of_augmented i f hm (j := 0) (k := 1) P
  obtain ⟨Q', q₁, q₂, qset⟩ := C.host_path_of_augmented i f hm (j := 0) (k := 1) Q
  have hd' : Disjoint (walkVertices P'.walk) (walkVertices Q'.walk) := by
    apply Set.disjoint_left.mpr
    intro z hp hq
    exact Set.disjoint_left.mp hd (pset.symm ▸ mem_image_of_mem _ hp) (qset.symm ▸ mem_image_of_mem _ hq)
  exact noRealTwist P' Q' hd' (C.real_before i f hm 0 (p₁.symm ▸ q₁.symm ▸ h₁))
    (C.real_before i f hm 1 (p₂.symm ▸ q₂.symm ▸ h₂))

def clawTunnelOrder (j i : Fin 3) (r s : Fin 4) : Prop :=
  (r = j.succ ∧ s = 0) ∨ (r = 0 ∧ s = i.succ)

/-- Replace the dummy spoke of an augmented tunnel by a real bridge
to a different leaf. Its interior is disjoint from the whole page. -/
theorem augmented_no_tunnel (hmarks : range f = C.marks i)
    (stable : C.hostBoundary.inducedLinkage.StableBridges)
    (noTunnel : ∀ j : Fin 3, i ≠ j → ¬ C.hostBoundary.HasTunnel (clawTunnelOrder j i)) :
    ¬ (R).HasTunnel railLinearNext := by
  suffices impossible : ∀ (P : (R).RailPath 1 1) (Q : (R).RailPath 1 0) (T : (R).RailPath 1 2),
      (R).Before 1 P.start Q.start → (R).Before 1 Q.start P.finish →
      (R).Before 1 P.start T.start → (R).Before 1 T.start P.finish →
      Disjoint (walkVertices P.walk) (walkVertices Q.walk) →
      Disjoint (walkVertices P.walk) (walkVertices T.walk) →
      (∀ ⦃x⦄, x ∈ walkVertices Q.walk → x ∈ walkVertices T.walk →
        x = Q.start ∧ x = T.start) → False by
    rintro ⟨l, k, r, hl, hr, P, Q, T, h₁, h₂, h₃, h₄, hpq, hpt, hqt⟩
    change l.val + 1 = k.val at hl
    change k.val + 1 = r.val at hr
    have hl0 : l = 0 := Fin.ext (by have := r.isLt; omega)
    have hk1 : k = 1 := Fin.ext (by have := r.isLt; omega)
    have hr2 : r = 2 := Fin.ext (by have := r.isLt; omega)
    subst l k r
    exact impossible P Q T h₁ h₂ h₃ h₄ hpq hpt hqt
  intro P Q T h₁ h₂ h₃ h₄ hpq hpt hqt
  obtain ⟨P', p₁, p₂, pset⟩ := C.host_path_of_augmented i f hm (j := 0) (k := 0) P
  obtain ⟨T', t₁, _, tset⟩ := C.host_path_of_augmented i f hm (j := 0) (k := 1) T
  obtain ⟨_, u, _, hqu, _⟩ := C.spoke_of_path i f hm hmarks Q.reversed
  change Q.start = Sum.inl (f u) at hqu
  have hu : f u ∈ C.marks i := hmarks ▸ mem_range_self u
  obtain ⟨j, hij, Q', hq', hpage⟩ := C.exit_path_of_mark hu (C.spine_bridge_has_leaf stable)
  have q₁ : Sum.inl Q'.start = Q.start := (congrArg Sum.inl hq').trans hqu.symm
  apply noTunnel j hij
  refine ⟨j.succ, 0, i.succ, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, P', Q', T',
    C.real_before i f hm 0 (p₁.symm ▸ q₁.symm ▸ h₁),
    C.real_before i f hm 0 (q₁.symm ▸ p₂.symm ▸ h₂),
    C.real_before i f hm 0 (p₁.symm ▸ t₁.symm ▸ h₃),
    C.real_before i f hm 0 (t₁.symm ▸ p₂.symm ▸ h₄), ?_, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' : Sum.inl x ∈ walkVertices P.walk := pset.symm ▸ mem_image_of_mem _ hx
    have hxpage := (C.real_mem_augmentedBoundary i f hm).mp (P.in_section hx')
    have h := hpage hy hxpage
    exact Set.disjoint_left.mp hpq hx' ((congrArg Sum.inl h).trans hqu.symm |>.symm ▸ Q.walk.start_mem_support)
  · apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp hpt (pset.symm ▸ mem_image_of_mem _ hx) (tset.symm ▸ mem_image_of_mem _ hy)
  · intro x hx hy
    have hy' : Sum.inl x ∈ walkVertices T.walk := tset.symm ▸ mem_image_of_mem _ hy
    have h := hpage hx ((C.real_mem_augmentedBoundary i f hm).mp (T.in_section hy'))
    have hx' : Sum.inl x ∈ walkVertices Q.walk :=
      ((congrArg Sum.inl h).trans hqu.symm).symm ▸ Q.walk.start_mem_support
    exact ⟨h.trans hq'.symm, Sum.inl_injective ((hqt hx' hy').2.trans t₁.symm)⟩

/-- The literature drawing lemma on the actual augmented page, with
the twist and tunnel exclusions on the four real rails. -/
theorem draw_augmentedPage [Finite V] (input : KNTWbdtw_2_3) (hG : IsSevenConnected G)
    (hmarks : range f = C.marks i)
    (horder : ∀ ⦃j k : Fin m⦄, j < k → (R).Before 1 (.inl (f j)) (.inl (f k)))
    (stable : (R).inducedLinkage.StableBridges)
    (hostStable : C.hostBoundary.inducedLinkage.StableBridges)
    (noRealTwist : ∀ P Q : C.hostBoundary.RailPath 0 i.succ,
      Disjoint (walkVertices P.walk) (walkVertices Q.walk) →
      C.hostBoundary.Before 0 P.start Q.start → C.hostBoundary.Before i.succ Q.finish P.finish → False)
    (noTunnel : ∀ j : Fin 3, i ≠ j → ¬ C.hostBoundary.HasTunnel (clawTunnelOrder j i)) :
    Nonempty (R).DiscDrawing := by
  apply (R).disc_of_no_obstructions input (by decide) stable
    (C.augmentedPage_portalFourConnected i f hG hm hmarks)
    (C.augmented_no_jump i f hm hmarks) _
    (C.augmented_no_tunnel i f hm hmarks hostStable noTunnel)
  rintro ⟨j, k, hnext, P, Q, hd, h₁, h₂⟩
  fin_cases j <;> fin_cases k <;>
    first
    | exact C.augmented_no_dummy_twist i f hm hmarks horder P Q hd h₁ h₂
    | exact C.augmented_no_real_twist i f hm noRealTwist P Q hd h₁ h₂
    | simp [railLinearNext] at hnext

end IsolatedRailClaw

end Paper2
