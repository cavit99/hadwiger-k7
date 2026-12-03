module

public import Paper2.ExtNT2016.SameSegmentShelter
public import Paper2.ExtNT2016.TunnelCore

/-! An escape from the sheltered segment to the opposite incident
face supplies the two departures used by the tunnel minor. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {Z : Set V}

/-- Replacement at directed ranks yields a bypass in the original
segment orientation, with every intermediate rank retired. -/
theorem bypass_at_directed_indices (e : LadderEdge) (rev : Bool) {l r : ℕ}
    (hlr : l < r) (hr : r ≤ (directedPath S (e, rev)).length)
    (Q : G.Walk ((directedPath S (e, rev)).getVert l) ((directedPath S (e, rev)).getVert r))
    (hQ : Q.IsPath) (hOff : walkInterior Q ⊆ (S.carrier.verts ∪ Z)ᶜ) :
    ∃ a b, ∃ R : SegmentBypass S Z e a b, walkInterior R.bypass = walkInterior Q ∧
      ∀ k, l < k → k < r → (directedPath S (e, rev)).getVert k ∈ walkInterior R.middle := by
  cases rev with
  | false =>
    obtain ⟨R, hR, hmid⟩ := exists_segmentBypass_at_indices e hlr hr Q hQ hOff
    exact ⟨_, _, R, congrArg walkInterior hR, hmid⟩
  | true =>
    let p := S.path e
    change r ≤ p.reverse.length at hr
    rw [Walk.length_reverse] at hr
    let a := p.length - r
    let b := p.length - l
    have hab : a < b := by dsimp [a, b]; omega
    have hbr : b ≤ p.length := Nat.sub_le ..
    have ha : p.reverse.getVert r = p.getVert a := p.getVert_reverse r
    have hb : p.reverse.getVert l = p.getVert b := p.getVert_reverse l
    let Q' : G.Walk (p.reverse.getVert l) (p.reverse.getVert r) := Q
    let W : G.Walk (p.getVert a) (p.getVert b) := Q'.reverse.copy ha hb
    have hW : W.support = Q.support.reverse :=
      (Walk.support_copy Q'.reverse ha hb).trans Q'.support_reverse
    have hWI : walkInterior W = walkInterior Q := by
      ext x
      change (x ∈ W.support ∧ x ≠ p.getVert a ∧ x ≠ p.getVert b) ↔
        (x ∈ Q.support ∧ x ≠ p.reverse.getVert l ∧ x ≠ p.reverse.getVert r)
      rw [hW, List.mem_reverse, ← ha, ← hb]
      exact and_congr_right' and_comm
    have hWp : W.IsPath := by
      rw [Walk.isPath_def, hW, List.nodup_reverse]
      exact hQ.support_nodup
    obtain ⟨R, hR, hmid⟩ := exists_segmentBypass_at_indices e hab hbr W hWp (hWI.symm ▸ hOff)
    refine ⟨_, _, R, (congrArg walkInterior hR).trans hWI, fun k hk₀ hk₁ => ?_⟩
    change p.reverse.getVert k ∈ walkInterior R.middle
    rw [Walk.getVert_reverse]
    exact hmid (p.length - k) (by dsimp [a]; omega) (by dsimp [b]; omega)

/-- A sheltered tripod and a path from inside its span to the
opposite incident face give the relaxed tunnel witness. -/
theorem SameSegmentTripod.exists_tunnelSpan {e : LadderEdge} {rev : Bool} {d y : V}
    (T : SameSegmentTripod S e rev d) (F F' : LadderFace) (hFF' : F ≠ F')
    (hF : F.uses e) (hF' : F'.uses e)
    (hdF : d ∈ F.boundary S) (hdF' : d ∉ F'.boundary S)
    (hyF' : y ∈ F'.boundary S) (hyF : y ∉ F.boundary S)
    (hP₁ : ∀ w ∈ T.first.walk.support, w ∉ Z)
    (hP₂ : ∀ w ∈ T.second.walk.support, w ∉ Z)
    {k : ℕ} (hk : T.shelters k) (Q : G.Walk ((directedPath S (e, rev)).getVert k) y)
    (hQ : Q.IsPath) (hQoff : walkInterior Q ⊆ (S.carrier.verts ∪ Z)ᶜ)
    (hQavoid : Disjoint (walkInterior Q) (walkInterior T.first.walk)) :
    ∃ U : TunnelSpan S Z, U.edge = e ∧ U.firstFace = F ∧ U.secondFace = F' ∧
      walkInterior U.reroute.bypass = walkInterior T.first.walk := by
  have hI₁ : walkInterior T.first.walk ⊆ (S.carrier.verts ∪ Z)ᶜ :=
    fun w ⟨hw, ha, hb⟩ H => H.elim (T.first.internal_off w hw ha hb) (hP₁ w hw)
  have hI₂ : walkInterior T.second.walk ⊆ (S.carrier.verts ∪ Z)ᶜ :=
    fun w ⟨hw, ha, hb⟩ H => H.elim (T.second.internal_off w hw ha hb) (hP₂ w hw)
  obtain ⟨a, b, R, hR, hRetired⟩ := bypass_at_directed_indices e rev
    (T.left_lt.trans T.right_lt) (Nat.le_of_lt_succ T.right.isLt) T.first.walk T.first.isPath hI₁
  let U : TunnelSpan S Z := {
    edge := e
    left := a
    right := b
    reroute := R
    firstFace := F
    secondFace := F'
    faces_ne := hFF'
    first_uses := hF
    second_uses := hF'
    x₂ := (directedPath S (e, rev)).getVert T.middle.val
    y₂ := d
    x₄ := (directedPath S (e, rev)).getVert k
    y₄ := y
    x₂_retired := hRetired T.middle.val T.left_lt T.right_lt
    x₄_retired := hRetired k hk.1 hk.2
    y₂_first := hdF
    y₂_not_second := hdF'
    y₄_second := hyF'
    y₄_not_first := hyF
    P₂ := T.second.walk
    P₄ := Q
    P₂_path := T.second.isPath
    P₄_path := hQ
    P₂_off := hI₂
    P₄_off := hQoff
    P₂_avoids_bypass := hR.symm ▸ T.disjoint.symm.mono (fun _ h => h.1) (fun _ h => h.1)
    P₄_avoids_bypass := hR.symm ▸ hQavoid
  }
  exact ⟨U, rfl, rfl, rfl, hR⟩

end Paper2.ExtNT2016
