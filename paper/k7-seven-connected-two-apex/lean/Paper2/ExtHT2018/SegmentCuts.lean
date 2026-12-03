module

public import Paper2.ExtHT2018.PinnedCross

/-! A subdivision gives a minor model with an independently chosen
retained edge on each segment. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

/-- An edge of a subdivision segment and the paths on either side. -/
structure SegmentCut (M : Subdivision F G) {a b : U} (e : F.Adj a b) where
  left : V
  right : V
  front : G.Walk (M.branch a) left
  edge : G.Adj left right
  back : G.Walk right (M.branch b)
  factor : (front.append edge.toWalk).append back = M.path e

namespace SegmentCut

variable {M : Subdivision F G} {a b : U} {e : F.Adj a b} (C : M.SegmentCut e)

theorem left_subset : C.front.support ⊆ (M.path e).support := by
  intro w hw
  rw [← C.factor, Walk.mem_support_append_iff, Walk.mem_support_append_iff]
  exact Or.inl (Or.inl hw)

theorem right_subset : C.back.support ⊆ (M.path e).support := by
  intro w hw
  rw [← C.factor, Walk.mem_support_append_iff]
  exact Or.inr hw

theorem disjoint_sides : C.front.support.Disjoint C.back.support := by
  rw [List.disjoint_left]
  intro w hw hw'
  have hp : ((C.front.append C.edge.toWalk).append C.back).IsPath := C.factor.symm ▸ M.isPath e
  have hp' : (C.front.append (C.edge.toWalk.append C.back)).IsPath := by
    simpa only [Walk.append_assoc] using hp
  have hleft : w = C.left := by
    by_contra hn
    exact hp'.ne_of_mem_support_of_append hn hw ((Walk.mem_support_append_iff _ _).mpr (Or.inr hw')) rfl
  have hright : w = C.right := by
    by_contra hn
    exact hp.ne_of_mem_support_of_append hn ((Walk.mem_support_append_iff _ _).mpr (Or.inl hw)) hw' rfl
  exact C.edge.ne (hleft.symm.trans hright)

private theorem left_branch {i : U} (hi : M.branch i ∈ C.front.support) : i = a :=
  (M.no_inner_branch e i (C.left_subset hi)).resolve_right
    (fun he => List.disjoint_left.mp C.disjoint_sides hi (he.symm ▸ C.back.end_mem_support))

private theorem right_branch {i : U} (hi : M.branch i ∈ C.back.support) : i = b :=
  (M.no_inner_branch e i (C.right_subset hi)).resolve_left
    (fun he => List.disjoint_left.mp C.disjoint_sides (he.symm ▸ C.front.start_mem_support) hi)

end SegmentCut

/-- Cut every segment at its selected host edge. The two pieces on
either side go to the corresponding branch bags. -/
theorem exists_minorModel_of_segmentCuts (M : Subdivision F G) [LinearOrder U]
    (cut : ∀ ⦃a b : U⦄ (h : F.Adj a b), a < b → M.SegmentCut h) :
    ∃ N : MinorModel F G,
      (∀ a, M.branch a ∈ N.bag a ∧ N.bag a ⊆ (M.image ⊤).verts) ∧
      ∀ ⦃a b : U⦄ (h : F.Adj a b) (hlt : a < b),
        {z | z ∈ (cut h hlt).front.support} ⊆ N.bag a ∧
          {z | z ∈ (cut h hlt).back.support} ⊆ N.bag b := by
  let bag (a : U) : Set V := {x | x = M.branch a ∨
    (∃ (b : U) (h : F.Adj a b) (hlt : a < b), x ∈ (cut h hlt).front.support) ∨
    ∃ (b : U) (h : F.Adj b a) (hlt : b < a), x ∈ (cut h hlt).back.support}
  have hr (a : U) : M.branch a ∈ bag a := Or.inl rfl
  have hleft {a b : U} (h : F.Adj a b) (hlt : a < b) :
      {z | z ∈ (cut h hlt).front.support} ⊆ bag a := fun _ hz => Or.inr (Or.inl ⟨b,h,hlt,hz⟩)
  have hright {a b : U} (h : F.Adj a b) (hlt : a < b) :
      {z | z ∈ (cut h hlt).back.support} ⊆ bag b := fun _ hz => Or.inr (Or.inr ⟨a,h,hlt,hz⟩)
  have hS (a : U) : bag a ⊆ (M.image ⊤).verts := by
    rintro x (rfl | ⟨b,h,hlt,hx⟩ | ⟨b,h,hlt,hx⟩)
    · exact Or.inl ⟨a,trivial,rfl⟩
    · exact Or.inr ⟨a,b,h,(cut h hlt).left_subset hx⟩
    · exact Or.inr ⟨b,a,h,(cut h hlt).right_subset hx⟩
  have branch (a w : U) (h : M.branch w ∈ bag a) : w = a := by
    rcases h with h | ⟨b,h,hlt,hw⟩ | ⟨b,h,hlt,hw⟩
    · exact M.branch.injective h
    · exact (cut h hlt).left_branch hw
    · exact (cut h hlt).right_branch hw
  have sep {a b c d : U} (h : F.Adj a b) (g : F.Adj c d) (hab : a < b) (hcd : c < d)
      (hne : a ≠ c ∨ b ≠ d) {x : V} (hh : x ∈ (M.path h).support)
      (hg : x ∈ (M.path g).support) : ∃ w, x = M.branch w := by
    have he : s(a,b) ≠ s(c,d) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hne.elim (fun h => h rfl) (fun h => h rfl)
      · exact lt_asymm hab hcd
    obtain ⟨w,hw,_,_⟩ := M.disjoint_paths h g he x hh hg
    exact ⟨w,hw⟩
  refine ⟨{bag := bag, connected := ?_,disjoint := ?_,contact := ?_},
    fun a => ⟨hr a,hS a⟩, fun {_ _} h hlt => ⟨hleft h hlt,hright h hlt⟩⟩
  · intro a
    let root : bag a := ⟨M.branch a,hr a⟩
    have reach (u : bag a) : (G.induce (bag a)).Reachable root u := by
      rcases u with ⟨u,hu⟩
      rcases hu with rfl | ⟨b,h,hlt,hu⟩ | ⟨b,h,hlt,hu⟩
      · exact Reachable.rfl
      · let p := (cut h hlt).front
        let f : G.induce {z | z ∈ p.support} →g G.induce (bag a) :=
          (G.induceHomOfLE (hleft h hlt)).toHom
        exact (p.connected_induce_support.preconnected ⟨M.branch a,p.start_mem_support⟩ ⟨u,hu⟩).map f
      · let p := (cut h hlt).back
        let f : G.induce {z | z ∈ p.support} →g G.induce (bag a) :=
          (G.induceHomOfLE (hright h hlt)).toHom
        exact (p.connected_induce_support.preconnected ⟨M.branch a,p.end_mem_support⟩ ⟨u,hu⟩).map f
    rw [connected_iff]
    exact ⟨fun a b => (reach a).symm.trans (reach b),⟨root⟩⟩
  · intro a b hne
    rw [Set.disjoint_left]
    intro x ha hb
    have noBranch (h : ∃ w, x = M.branch w) : False := by
      obtain ⟨w,rfl⟩ := h
      exact hne ((branch a w ha).symm.trans (branch b w hb))
    rcases ha with he | ⟨c,h,ha',hx⟩ | ⟨c,h,ha',hx⟩
    · exact noBranch ⟨a,he⟩
    all_goals rcases hb with he | ⟨d,g,hb',hy⟩ | ⟨d,g,hb',hy⟩
    · exact noBranch ⟨b,he⟩
    · exact noBranch (sep h g ha' hb' (Or.inl hne) ((cut h ha').left_subset hx) ((cut g hb').left_subset hy))
    · by_cases hac : a = d
      · subst d
        by_cases hbc : c = b
        · subst c
          exact List.disjoint_left.mp (cut h ha').disjoint_sides hx hy
        · exact noBranch (sep h g ha' hb' (Or.inr hbc) ((cut h ha').left_subset hx) ((cut g hb').right_subset hy))
      · exact noBranch (sep h g ha' hb' (Or.inl hac) ((cut h ha').left_subset hx) ((cut g hb').right_subset hy))
    · exact noBranch ⟨b,he⟩
    · by_cases hcb : c = b
      · subst c
        by_cases had : a = d
        · subst d
          exact List.disjoint_left.mp (cut h ha').disjoint_sides hy hx
        · exact noBranch (sep h g ha' hb' (Or.inr had) ((cut h ha').right_subset hx) ((cut g hb').left_subset hy))
      · exact noBranch (sep h g ha' hb' (Or.inl hcb) ((cut h ha').right_subset hx) ((cut g hb').left_subset hy))
    · exact noBranch (sep h g ha' hb' (Or.inr hne) ((cut h ha').right_subset hx) ((cut g hb').right_subset hy))
  · intro a b h
    rcases lt_or_gt_of_ne h.ne with ha | hb
    · exact ⟨(cut h ha).left,hleft h ha (cut h ha).front.end_mem_support,
        (cut h ha).right,hright h ha (cut h ha).back.start_mem_support,(cut h ha).edge⟩
    · exact ⟨(cut h.symm hb).right,hright h.symm hb (cut h.symm hb).back.start_mem_support,
        (cut h.symm hb).left,hleft h.symm hb (cut h.symm hb).front.end_mem_support,(cut h.symm hb).edge.symm⟩

end Paper2.Surfaces.HegdeThomas.Subdivision
