module

public import Paper2.StationaryCrossOrder

/-! Shift the at-most-one ordinary end to the bottom rail in an
outer collar, then prolong the stationary end along the far rail
strictly inward of that shift. -/

@[expose] public section

namespace Paper2.CapModels

open Set SimpleGraph PathRailShifts

variable {V : Type} {G : SimpleGraph V} {q n t : ℕ}
variable {D : RailDecomp G q (n + 1)} {ρ : Fin t ↪ Fin q}
variable {a b c u v : Fin (n + 1)} {d : V}

def onePosition (i : Fin t) : Positions 1 t :=
  OrderEmbedding.ofStrictMono (fun _ => i) (fun j k h => (h.ne (Subsingleton.elim j k)).elim)

/-- The disjoint bottom and far arms of the chosen end. The cut order
controls support, and the endpoint indices record the direction of
the move regardless of the chosen side. -/
structure EndShift (D : RailDecomp G q (n + 1)) (ρ : Fin t ↪ Fin q)
    (a b old fresh : Fin (n + 1)) (d : V) (s bottom far : Fin t) (hab : a ≤ b) where
  bottomArm : G.Walk (D.contact old (ρ s)) (D.contact fresh (ρ bottom))
  farArm : G.Walk d (D.contact fresh (ρ far))
  bottomInside : walkVertices bottomArm ⊆ D.advancingSectionVertices hab ρ
  farInside : walkVertices farArm ⊆ insert d (D.advancingSectionVertices hab ρ)
  bottomOld : ∀ x ∈ walkVertices bottomArm, x ∈ D.cuts.decomposition.portal old → x = D.contact old (ρ s)
  bottomFresh : ∀ x ∈ walkVertices bottomArm, x ∈ D.cuts.decomposition.portal fresh →
    x = D.contact fresh (ρ bottom)
  farOld : ∀ x ∈ walkVertices farArm, x ≠ d → x ∉ D.cuts.decomposition.portal old
  farFresh : ∀ x ∈ walkVertices farArm, x ≠ d → x ∈ D.cuts.decomposition.portal fresh →
    x = D.contact fresh (ρ far)
  disjoint : Disjoint (walkVertices bottomArm) (walkVertices farArm)

theorem left_end_shift (hom : D.Homogeneous) (moving : ∀ i, ¬ D.Stationary (ρ i))
    (ref : Fin n) (adjacent : ∀ i j, i.val + 1 = j.val →
      D.BridgeAdjacent ref.castSucc_le_succ (ρ i) (ρ j))
    (hwidth : a.val + 6*t^2 ≤ c.val) (hac : a < c) (hcu : c < u) (huv : u < v)
    (stat : d ∈ D.stationaryVertices) (s bottom far : Fin t) (hbf : bottom ≠ far)
    {x : V} (hx : x ∈ (D.route huv.le (ρ far)).support) (edge : G.Adj d x) :
    Nonempty (EndShift D ρ a v a v d s bottom far (hac.trans (hcu.trans huv)).le) := by
  let hcv := hcu.le.trans huv.le
  have ht : 1 ≤ t := Nat.succ_le_of_lt (Nat.zero_lt_of_lt bottom.isLt)
  obtain ⟨R⟩ := route_collar (s := onePosition s) (d := onePosition bottom)
    hom moving ht hwidth ref adjacent
  let U := Routing.straight (s := onePosition bottom) hcv moving
  let W := R.append hom hac.le hcv U
  let F := FarEndArm.atRight huv.le hx edge
  refine ⟨{
    bottomArm := W.walk 0
    farArm := F.walk
    bottomInside := W.component 0 _
    farInside := ?_
    bottomOld := W.onlyLeft 0
    bottomFresh := W.onlyRight 0
    farOld := ?_
    farFresh := fun _ h hn hp => F.meets_portal_only h hn hp
    disjoint := ?_ }⟩
  · exact F.support_in_carrier.trans (Set.insert_subset_insert
      (component_mono ρ (hac.trans (hcu.trans huv)).le huv.le (hac.trans hcu).le le_rfl))
  · intro y hy hd hp
    have hs := F.clean (moving far) ⟨hy,hd⟩
    have hsep := RailDecomp.slabs_inter_disjoint_off_stationary hom (a := a) (d := v) (hac.trans hcu)
    exact Set.disjoint_left.mp hsep ⟨PortalCollars.portal_self_slab hp,hs.2⟩ hs
  · apply Set.disjoint_left.mpr
    intro y hy hz
    rcases ((R.walk 0).mem_support_append_iff _).mp hy with h | h
    · exact Set.disjoint_left.mp (F.disjoint_earlier_shift R hom hcu stat (moving far) 0) hz h
    · exact Set.disjoint_left.mp (F.disjoint_moving_rail stat hcv hbf (moving bottom)) hz h

theorem right_end_shift (hom : D.Homogeneous) (moving : ∀ i, ¬ D.Stationary (ρ i))
    (ref : Fin n) (adjacent : ∀ i j, i.val + 1 = j.val →
      D.BridgeAdjacent ref.castSucc_le_succ (ρ i) (ρ j))
    (hwidth : c.val + 6*t^2 ≤ b.val) (hcb : c < b) (hvc : v < c) (huv : u < v)
    (stat : d ∈ D.stationaryVertices) (s bottom far : Fin t) (hbf : bottom ≠ far)
    {x : V} (hx : x ∈ (D.route huv.le (ρ far)).support) (edge : G.Adj d x) :
    Nonempty (EndShift D ρ u b b u d s bottom far ((huv.trans hvc).trans hcb).le) := by
  let huc := huv.le.trans hvc.le
  have ht : 1 ≤ t := Nat.succ_le_of_lt (Nat.zero_lt_of_lt bottom.isLt)
  obtain ⟨R⟩ := route_collar (s := onePosition bottom) (d := onePosition s)
    hom moving ht hwidth ref adjacent
  let U := Routing.straight (s := onePosition bottom) huc moving
  let W := U.append hom huc hcb.le R
  let F := FarEndArm.atLeft huv.le hx edge
  have reverseSupport : walkVertices (W.walk 0).reverse = walkVertices (W.walk 0) := by
    ext y
    change y ∈ (W.walk 0).reverse.support ↔ y ∈ (W.walk 0).support
    rw [Walk.support_reverse,List.mem_reverse]
  refine ⟨{
    bottomArm := (W.walk 0).reverse
    farArm := F.walk
    bottomInside := fun x h => W.component 0 _ (reverseSupport ▸ h)
    farInside := ?_
    bottomOld := fun x h hp => W.onlyRight 0 x (reverseSupport ▸ h) hp
    bottomFresh := fun x h hp => W.onlyLeft 0 x (reverseSupport ▸ h) hp
    farOld := ?_
    farFresh := fun _ h hn hp => F.meets_portal_only h hn hp
    disjoint := ?_ }⟩
  · exact F.support_in_carrier.trans (Set.insert_subset_insert
      (component_mono ρ ((huv.trans hvc).trans hcb).le huv.le le_rfl (hvc.trans hcb).le))
  · intro y hy hd hp
    have hs := F.clean (moving far) ⟨hy,hd⟩
    have hsep := RailDecomp.slabs_inter_disjoint_off_stationary hom (a := u) (d := b) (hvc.trans hcb)
    exact Set.disjoint_left.mp hsep hs ⟨PortalCollars.portal_self_slab hp,hs.2⟩
  · apply Set.disjoint_left.mpr
    intro y hy hz
    have hy' : y ∈ walkVertices (W.walk 0) := reverseSupport ▸ hy
    rcases ((U.walk 0).mem_support_append_iff _).mp hy' with h | h
    · exact Set.disjoint_left.mp (F.disjoint_moving_rail stat huc hbf (moving bottom)) hz h
    · exact Set.disjoint_left.mp (F.disjoint_later_shift R hom hvc stat (moving far) 0) hz h

end Paper2.CapModels
