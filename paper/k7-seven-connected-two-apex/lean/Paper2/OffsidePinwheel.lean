module

public import Paper2.ReturnExact
public import Paper2.OrdinaryPinwheel
public import Paper2.MobiusPinwheel
public import Paper2.HandoffRouting

/-! Closing an off-side ladder by the two returns. -/

@[expose] public section

namespace Paper2
namespace OffsidePinwheel

open GraphMinor Set SimpleGraph
open OrdinaryPinwheel (LadderVertex LadderEdge LadderSubdivision)

variable {V : Type} {G : SimpleGraph V}

abbrev Cap := Fin 2 × Bool
abbrev OpenVertex := LadderVertex ⊕ Cap

inductive OpenEdge where
  | rail (side : Fin 2) (i : Fin 103)
  | rung (i : Fin 104)
  | near (side : Fin 2)
  | far (side : Fin 2)
  deriving DecidableEq

def OpenEdge.first : OpenEdge → OpenVertex
  | .rail s i => .inl (s, i.castSucc)
  | .rung i => .inl (0, i)
  | .near s => .inr (s, false)
  | .far s => .inl (s, Fin.last 103)

def OpenEdge.last : OpenEdge → OpenVertex
  | .rail s i => .inl (s, i.succ)
  | .rung i => .inl (1, i)
  | .near s => .inl (s, 0)
  | .far s => .inr (s, true)

theorem OpenEdge.ends_ne (e : OpenEdge) : e.first ≠ e.last := by
  cases e <;> simp [OpenEdge.first, OpenEdge.last]
  intro h
  have h' := congrArg Fin.val h
  simp at h'

/-- Two open rims, their rungs, and the four tails from the first and
last rungs to the actual inner collar contacts. -/
structure OpenLadder (G : SimpleGraph V) where
  vertex : OpenVertex ↪ V
  path : ∀ e : OpenEdge, G.Walk (vertex e.first) (vertex e.last)
  isPath : ∀ e, (path e).IsPath
  contact : ∀ e j, vertex j ∈ (path e).support → j = e.first ∨ j = e.last
  shared : ∀ ⦃e f⦄, e ≠ f → ∀ x, x ∈ (path e).support → x ∈ (path f).support →
    x ∈ Set.range vertex

def OpenLadder.near (L : OpenLadder G) : Fin 2 ↪ V :=
  ⟨fun s => L.vertex (.inr (s, false)), by intro _ _ h; simpa using L.vertex.injective h⟩

def OpenLadder.far (L : OpenLadder G) : Fin 2 ↪ V :=
  ⟨fun s => L.vertex (.inr (s, true)), by intro _ _ h; simpa using L.vertex.injective h⟩

theorem OpenLadder.disjoint_caps (L : OpenLadder G) : Disjoint (range L.near) (range L.far) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨s, rfl⟩ ⟨t, ht⟩
  have he := L.vertex.injective (show L.vertex (.inr (t, true)) = L.vertex (.inr (s, false)) from ht)
  cases he

/-- An oriented return beginning at each far cap, paired by a permutation
with the near caps. A return meets the open ladder only at its own caps. -/
structure LadderReturns (L : OpenLadder G) where
  pairing : Fin 2 ≃ Fin 2
  path : ∀ s, G.Walk (L.far s) (L.near (pairing s))
  isPath : ∀ s, (path s).IsPath
  disjoint : Pairwise fun s t => Disjoint (walkVertices (path s)) (walkVertices (path t))
  clean : ∀ s e x, x ∈ (path s).support → x ∈ (L.path e).support →
    x = L.far s ∨ x = L.near (pairing s)

/-- Saturated two-path linkage gives the entire cap pairing. The
disjointness of the linkage excludes visits to the opposite return's
cap, even when that cap is an endpoint of an open rail segment. -/
noncomputable def LadderReturns.ofLinkageScoped [Finite V] (L : OpenLadder G) {H : SimpleGraph V}
    (hHG : H ≤ G) (P : Fin 2 → PathFromTo H (range L.near) (range L.far))
    (hP : Pairwise fun i j => Disjoint (walkVertices (P i).walk) (walkVertices (P j).walk))
    (hClean : ∀ i e x, x ∈ (P i).walk.support → x ∈ (L.path e).support →
      x ∈ range L.far ∪ range L.near) :
    {R : LadderReturns L // ∀ s, ∃ i, walkVertices (R.path s) = walkVertices (P i).walk} := by
  let A := range L.near
  let B := range L.far
  have hA : A.ncard = 2 := by rw [Set.ncard_range_of_injective L.near.injective, Nat.card_fin]
  have hB : B.ncard = 2 := by rw [Set.ncard_range_of_injective L.far.injective, Nat.card_fin]
  obtain ⟨h₁, h₂⟩ := linkage_saturates hP hA hB
  let nearE : Fin 2 ≃ A := Equiv.ofBijective _ h₁
  let farE : Fin 2 ≃ B := Equiv.ofBijective _ h₂
  let nearC : Fin 2 ≃ A := Equiv.ofBijective (fun i => ⟨L.near i, ⟨i, rfl⟩⟩)
    ⟨fun _ _ h => L.near.injective (congrArg Subtype.val h),
      fun x => x.property.elim (fun i hi => ⟨i, Subtype.ext hi⟩)⟩
  let farC : Fin 2 ≃ B := Equiv.ofBijective (fun i => ⟨L.far i, ⟨i, rfl⟩⟩)
    ⟨fun _ _ h => L.far.injective (congrArg Subtype.val h),
      fun x => x.property.elim (fun i hi => ⟨i, Subtype.ext hi⟩)⟩
  let index : Fin 2 ≃ Fin 2 := farC.trans farE.symm
  let pairing : Fin 2 ≃ Fin 2 := index.trans (nearE.trans nearC.symm)
  have farEq (s : Fin 2) : (P (index s)).last = L.far s :=
    congrArg Subtype.val (farE.apply_symm_apply (farC s))
  have nearEq (s : Fin 2) : (P (index s)).first = L.near (pairing s) :=
    (congrArg Subtype.val (nearC.apply_symm_apply (nearE (index s)))).symm
  let ret (s : Fin 2) := ((P (index s)).walk.reverse.mapLe hHG).copy (farEq s) (nearEq s)
  have hSupport (s : Fin 2) : (ret s).support = (P (index s)).walk.support.reverse := by
    simp only [ret, Walk.support_copy, Walk.support_mapLe_eq_support, Walk.support_reverse]
  refine ⟨⟨pairing, ret, ?_, ?_, ?_⟩, ?_⟩
  · intro s
    simpa [ret] using ((P (index s)).isPath.reverse.mapLe hHG)
  · intro s t hst
    have h := hP (fun he => hst (index.injective he))
    simpa only [walkVertices, hSupport, List.mem_reverse] using h
  · intro s e x hx hy
    rw [hSupport, List.mem_reverse] at hx
    have hPorts : range L.far ∪ range L.near ⊆ A ∪ B := by
      rw [Set.union_comm]
    rcases linkage_portal_contacts hP hA hB hPorts (hClean (index s) e x hx hy) hx with hx | hx
    · exact Or.inr (hx.trans (nearEq s))
    · exact Or.inl (hx.trans (farEq s))
  · exact fun s => ⟨index s, by simp only [walkVertices, hSupport, List.mem_reverse]⟩

noncomputable def LadderReturns.ofLinkage [Finite V] (L : OpenLadder G) {H : SimpleGraph V}
    (hHG : H ≤ G) (P : Fin 2 → PathFromTo H (range L.near) (range L.far))
    (hP : Pairwise fun i j => Disjoint (walkVertices (P i).walk) (walkVertices (P j).walk))
    (hClean : ∀ i e x, x ∈ (P i).walk.support → x ∈ (L.path e).support →
      x ∈ range L.far ∪ range L.near) : LadderReturns L :=
  (LadderReturns.ofLinkageScoped L hHG P hP hClean).val

/-- A permutation of the two rims either fixes both rims or swaps both. -/
theorem pairing_straight_or_swapped (τ : Fin 2 ≃ Fin 2) :
    (∀ s, τ s = s) ∨ (∀ s, τ s ≠ s) := by
  have labels (s : Fin 2) : s = 0 ∨ s = 1 := by
    fin_cases s <;> simp
  by_cases h : τ 0 = 0
  · left
    intro i
    fin_cases i
    · exact h
    · exact (labels (τ 1)).resolve_left (fun he =>
        (show (0 : Fin 2) ≠ 1 by decide) (τ.injective (h.trans he.symm)))
  · right
    intro i
    fin_cases i
    · exact h
    · intro he
      have h0 : τ 0 = 1 := (labels (τ 0)).resolve_left h
      exact (show (0 : Fin 2) ≠ 1 by decide) (τ.injective (h0.trans he.symm))

def seam (s : Fin 2) : LadderEdge := .rim s (Fin.last 103)

def closedFinish (τ : Fin 2 ≃ Fin 2) : LadderEdge → LadderVertex
  | .rung i => (1, i)
  | .rim s i => Fin.lastCases (τ s, 0) (fun j => (s, j.succ)) i

def OpenEdge.owner (τ : Fin 2 ≃ Fin 2) : OpenEdge → LadderEdge
  | .rail s i => .rim s i.castSucc
  | .rung i => .rung i
  | .near s => seam (τ.symm s)
  | .far s => seam s

theorem OpenEdge.foot_ends (τ : Fin 2 ≃ Fin 2) (e : OpenEdge) {j : LadderVertex}
    (hj : .inl j = e.first ∨ .inl j = e.last) :
    j = (e.owner τ).start ∨ j = closedFinish τ (e.owner τ) := by
  cases e with
  | rail s i =>
    simpa [OpenEdge.first, OpenEdge.last, OpenEdge.owner, closedFinish, LadderEdge.start] using hj
  | rung i =>
    simpa [OpenEdge.first, OpenEdge.last, OpenEdge.owner, closedFinish, LadderEdge.start] using hj
  | near s =>
    right
    rw [OpenEdge.owner, seam, closedFinish, Fin.lastCases_last, τ.apply_symm_apply]
    simpa [OpenEdge.first, OpenEdge.last] using hj
  | far s =>
    left
    simpa [OpenEdge.first, OpenEdge.last, OpenEdge.owner, seam, LadderEdge.start] using hj

theorem OpenEdge.cap_owner (τ : Fin 2 ≃ Fin 2) (e : OpenEdge) {s : Fin 2} {b : Bool}
    (h : .inr (s, b) = e.first ∨ .inr (s, b) = e.last) :
    e.owner τ = seam (if b then s else τ.symm s) := by
  cases e <;> simp_all [OpenEdge.first, OpenEdge.last, OpenEdge.owner]

theorem closedFinish_straight (τ : Fin 2 ≃ Fin 2) (h : ∀ s, τ s = s) (e : LadderEdge) :
    closedFinish τ e = e.finish := by
  cases e with
  | rung _ => rfl
  | rim s i =>
    cases i using Fin.lastCases with
    | last =>
      rw [closedFinish, Fin.lastCases_last, h, LadderEdge.finish]
      congr
    | cast j =>
      simp only [closedFinish, LadderEdge.finish, Fin.lastCases_castSucc, Prod.mk.injEq, true_and]
      apply Fin.ext
      rw [Fin.val_add, Fin.val_succ, Fin.val_castSucc]
      exact (Nat.mod_eq_of_lt (by have := j.isLt; omega)).symm

variable {L : OpenLadder G} (R : LadderReturns L)

def feet (L : OpenLadder G) : LadderVertex ↪ V :=
  ⟨fun j => L.vertex (.inl j), fun _ _ h => Sum.inl.inj (L.vertex.injective h)⟩

namespace LadderReturns

def ClosedCover (e : LadderEdge) : Set V :=
  {x | (∃ p, p.owner R.pairing = e ∧ x ∈ (L.path p).support) ∨
    ∃ s, seam s = e ∧ x ∈ (R.path s).support}

def seamWalk (s : Fin 2) :
    G.Walk (feet L (s, Fin.last 103)) (feet L (R.pairing s, 0)) :=
  (L.path (.far s)).append ((R.path s).append (L.path (.near (R.pairing s))))

noncomputable def seamPath (s : Fin 2) :
    G.Walk (feet L (s, Fin.last 103)) (feet L (R.pairing s, 0)) := by
  classical
  exact (R.seamWalk s).toPath.val

theorem seamPath_isPath (s : Fin 2) : (R.seamPath s).IsPath := by
  classical
  exact (R.seamWalk s).toPath.property

theorem seamPath_covered (s : Fin 2) : walkVertices (R.seamPath s) ⊆ R.ClosedCover (seam s) := by
  classical
  intro x hx
  have h := (R.seamWalk s).support_toPath_subset_support hx
  dsimp [seamWalk] at h
  rcases (Walk.mem_support_append_iff _ _).mp h with h | h
  · exact Or.inl ⟨.far s, rfl, h⟩
  rcases (Walk.mem_support_append_iff _ _).mp h with h | h
  · exact Or.inr ⟨s, rfl, h⟩
  · exact Or.inl ⟨.near (R.pairing s), by simp [OpenEdge.owner], h⟩

def railPiece (s : Fin 2) (i : Fin 103) :
    G.Walk (feet L (LadderEdge.rim s i.castSucc).start)
      (feet L (closedFinish R.pairing (.rim s i.castSucc))) :=
  (L.path (.rail s i)).copy rfl (by rw [closedFinish, Fin.lastCases_castSucc]; rfl)

noncomputable def closedPath : ∀ e : LadderEdge,
    G.Walk (feet L e.start) (feet L (closedFinish R.pairing e))
  | .rung i => L.path (.rung i)
  | .rim s i => Fin.lastCases
      (motive := fun i => G.Walk (feet L (LadderEdge.rim s i).start)
        (feet L (closedFinish R.pairing (.rim s i))))
      (R.seamPath s) (R.railPiece s) i

theorem closedPath_seam (s : Fin 2) : R.closedPath (seam s) = R.seamPath s :=
  @Fin.lastCases_last 103 (fun i => G.Walk (feet L (LadderEdge.rim s i).start)
    (feet L (closedFinish R.pairing (.rim s i)))) (R.seamPath s) (R.railPiece s)

theorem closedPath_rail_support (s : Fin 2) (i : Fin 103) :
    (R.closedPath (.rim s i.castSucc)).support = (L.path (.rail s i)).support := by
  have he : R.closedPath (.rim s i.castSucc) = R.railPiece s i :=
    @Fin.lastCases_castSucc 103 (fun i => G.Walk (feet L (LadderEdge.rim s i).start)
      (feet L (closedFinish R.pairing (.rim s i)))) (R.seamPath s) (R.railPiece s) i
  rw [he]
  exact Walk.support_copy (L.path (.rail s i)) rfl (by rw [closedFinish, Fin.lastCases_castSucc]; rfl)

theorem closedPath_isPath (e : LadderEdge) : (R.closedPath e).IsPath := by
  cases e with
  | rung i => exact L.isPath (.rung i)
  | rim s i =>
    cases i using Fin.lastCases with
    | last =>
      change (R.closedPath (seam s)).IsPath
      rw [R.closedPath_seam]
      exact R.seamPath_isPath s
    | cast i =>
      apply Walk.IsPath.mk'
      rw [R.closedPath_rail_support]
      exact (L.isPath (.rail s i)).support_nodup

theorem closedPath_covered (e : LadderEdge) : walkVertices (R.closedPath e) ⊆ R.ClosedCover e := by
  cases e with
  | rung i => exact fun _ hx => Or.inl ⟨.rung i, rfl, hx⟩
  | rim s i =>
    cases i using Fin.lastCases with
    | last =>
      intro x hx
      change x ∈ (R.closedPath (seam s)).support at hx
      rw [R.closedPath_seam] at hx
      exact R.seamPath_covered s hx
    | cast i =>
      exact fun x hx => Or.inl ⟨.rail s i, rfl, by
        change x ∈ (R.closedPath (.rim s i.castSucc)).support at hx
        rwa [R.closedPath_rail_support] at hx⟩

theorem foot_contact {j : LadderVertex} {e : LadderEdge} (h : feet L j ∈ R.ClosedCover e) :
    j = e.start ∨ j = closedFinish R.pairing e := by
  rcases h with ⟨p, rfl, hp⟩ | ⟨s, _, h⟩
  · exact p.foot_ends R.pairing (L.contact p _ hp)
  · have h₁ : feet L j ≠ L.far s := by intro e; cases L.vertex.injective e
    have h₂ : feet L j ≠ L.near (R.pairing s) := by intro e; cases L.vertex.injective e
    exact ((R.clean s (.rung j.2) _ h (by
      obtain ⟨s, i⟩ := j
      fin_cases s
      · exact (L.path (.rung i)).start_mem_support
      · exact (L.path (.rung i)).end_mem_support)).elim h₁ h₂).elim

theorem cap_contact {s : Fin 2} {b : Bool} {e : LadderEdge}
    (h : L.vertex (.inr (s, b)) ∈ R.ClosedCover e) :
    e = seam (if b then s else R.pairing.symm s) := by
  rcases h with ⟨p, rfl, hp⟩ | ⟨t, rfl, ht⟩
  · exact p.cap_owner R.pairing (L.contact p _ hp)
  · have hx : ∃ p, L.vertex (.inr (s, b)) ∈ (L.path p).support := by
      cases b
      · exact ⟨.near s, (L.path (.near s)).start_mem_support⟩
      · exact ⟨.far s, (L.path (.far s)).end_mem_support⟩
    obtain ⟨p, hp⟩ := hx
    rcases (R.clean t p _ ht hp) with he | he
    · have eq := L.vertex.injective (show L.vertex (.inr (s, b)) = L.vertex (.inr (t, true)) from he)
      cases eq
      rfl
    · have eq := L.vertex.injective
        (show L.vertex (.inr (s, b)) = L.vertex (.inr (R.pairing t, false)) from he)
      cases eq
      simp

theorem shared_cover {e f : LadderEdge} (hef : e ≠ f) {x : V}
    (he : x ∈ R.ClosedCover e) (hf : x ∈ R.ClosedCover f) : x ∈ range (feet L) := by
  have capImpossible {s : Fin 2} {b : Bool} (hx : x = L.vertex (.inr (s, b))) : False :=
    hef ((R.cap_contact (hx ▸ he)).trans (R.cap_contact (hx ▸ hf)).symm)
  rcases he with ⟨p, hp, hxp⟩ | ⟨s, hs, hxs⟩ <;>
    rcases hf with ⟨q, hq, hxq⟩ | ⟨t, ht, hxt⟩
  · have hpq : p ≠ q := fun he => hef (hp.symm.trans (he.symm ▸ hq))
    obtain ⟨j, hj⟩ := L.shared hpq x hxp hxq
    rcases j with j | ⟨s, b⟩
    · exact ⟨j, hj⟩
    · exact (capImpossible hj.symm).elim
  · rcases R.clean t p x hxt hxp with he | he
    · exact (capImpossible (s := t) (b := true) he).elim
    · exact (capImpossible (s := R.pairing t) (b := false) he).elim
  · rcases R.clean s q x hxs hxq with he | he
    · exact (capImpossible (s := s) (b := true) he).elim
    · exact (capImpossible (s := R.pairing s) (b := false) he).elim
  · have hst : s ≠ t := fun he => hef (hs.symm.trans (he.symm ▸ ht))
    exact (Set.disjoint_left.mp (R.disjoint hst) hxs hxt).elim

/-- Straight pairing closes both rims without a twist. -/
noncomputable def ordinarySubdivision (h : ∀ s, R.pairing s = s) : LadderSubdivision G where
  vertex := feet L
  path e := (R.closedPath e).copy rfl (congrArg (feet L) (closedFinish_straight R.pairing h e))
  isPath e := by simpa only [Walk.isPath_copy] using R.closedPath_isPath e
  avoidsBranches e x hx h₁ h₂ := by
    rintro ⟨j, rfl⟩
    rw [Walk.support_copy] at hx
    rcases R.foot_contact (R.closedPath_covered e hx) with he | he
    · exact h₁ (congrArg (feet L) he)
    · exact h₂ (congrArg (feet L) (he.trans (closedFinish_straight R.pairing h e)))
  privateInteriors := by
    intro e f hef x hx hx₁ hx₂ hy _ _
    rw [Walk.support_copy] at hx hy
    obtain ⟨j, rfl⟩ := R.shared_cover hef (R.closedPath_covered e hx) (R.closedPath_covered f hy)
    rcases R.foot_contact (R.closedPath_covered e hx) with he | he
    · exact hx₁ (congrArg (feet L) he)
    · exact hx₂ (congrArg (feet L) (he.trans (closedFinish_straight R.pairing h e)))

end LadderReturns

theorem ladderReturns_of_frame_scoped [Finite V] {q n : ℕ} (D : RailDecomp G q (n + 1))
    (F : ReturnFrame q (n + 1)) (hG : IsSevenConnected G) (h : D.Homogeneous)
    {held nominated : Set (Fin q)} {deleted : Set V}
    (hHeld : held ⊆ D.movingRails) (hNom : nominated ⊆ held)
    (hNomSize : nominated.ncard = 2) (hDeleted : deleted ⊆ D.stationaryVertices)
    (budget : deleted.ncard + held.ncard + 2 ≤ 7) (L : OpenLadder G)
    (near : range L.near = F.nominatedVertices D nominated false)
    (far : range L.far = F.nominatedVertices D nominated true)
    (clean : ∀ e, walkVertices (L.path e) ∩ F.retainedVertices D held nominated deleted ⊆
      range L.far ∪ range L.near) :
    ∃ R : LadderReturns L, ∀ s, walkVertices (R.path s) ⊆ F.retainedVertices D held nominated deleted := by
  have links := F.linkage_exact hG h hHeld hNom hNomSize hDeleted budget
  rw [← near, ← far] at links
  obtain ⟨P, hP⟩ := links
  have retained (i : Fin 2) : walkVertices (P i).walk ⊆ F.retainedVertices D held nominated deleted := by
    intro x hx
    have hnil : ¬ (P i).walk.Nil := fun h =>
      Set.disjoint_left.mp L.disjoint_caps (P i).first_mem (h.eq.symm ▸ (P i).last_mem)
    obtain ⟨a, ha, hxa⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hnil).mp hx
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxa
    have he : (F.returnSupportGraph D held nominated deleted).Adj x y :=
      (P i).walk.edges_subset_edgeSet ha
    exact he.1.2.1
  let Q := LadderReturns.ofLinkageScoped L F.returnSupportGraph_le P hP
    (fun i e x hx hy => clean e ⟨hy, retained i hx⟩)
  refine ⟨Q.val, fun s => ?_⟩
  obtain ⟨i, hi⟩ := Q.property s
  rw [hi]
  exact retained i

theorem ladderReturns_of_frame [Finite V] {q n : ℕ} (D : RailDecomp G q (n + 1))
    (F : ReturnFrame q (n + 1)) (hG : IsSevenConnected G) (h : D.Homogeneous)
    {held nominated : Set (Fin q)} {deleted : Set V}
    (hHeld : held ⊆ D.movingRails) (hNom : nominated ⊆ held)
    (hNomSize : nominated.ncard = 2) (hDeleted : deleted ⊆ D.stationaryVertices)
    (budget : deleted.ncard + held.ncard + 2 ≤ 7) (L : OpenLadder G)
    (near : range L.near = F.nominatedVertices D nominated false)
    (far : range L.far = F.nominatedVertices D nominated true)
    (clean : ∀ e, walkVertices (L.path e) ∩ F.retainedVertices D held nominated deleted ⊆
      range L.far ∪ range L.near) : Nonempty (LadderReturns L) := by
  obtain ⟨R, _⟩ := ladderReturns_of_frame_scoped D F hG h hHeld hNom hNomSize hDeleted budget L near far clean
  exact ⟨R⟩

def markIndex (i : Fin 52) : Fin 104 := ⟨2 * i.val + 1, by omega⟩

/-- A literal common neighbour of the two stationary hubs, with a path to
the marked rung. The path can be trivial when the common neighbour is
already on the rung. -/
structure MarkedContact (L : OpenLadder G) (hubs : Fin 2 ↪ V) (i : Fin 52) where
  common : V
  mark : V
  mark_mem : mark ∈ (L.path (.rung (markIndex i))).support
  mark_near : mark ≠ feet L (0, markIndex i)
  mark_far : mark ≠ feet L (1, markIndex i)
  commonAdj : ∀ a, G.Adj (hubs a) common
  connector : G.Walk common mark
  isPath : connector.IsPath
  avoids : ∀ e x, x ∈ connector.support → x ≠ mark → x ∉ (L.path e).support
  avoids_hubs : Disjoint (walkVertices connector) (range hubs)

structure Marks (L : OpenLadder G) (R : LadderReturns L) (hubs : Fin 2 ↪ V) where
  contacts : ∀ i : Fin 52, MarkedContact L hubs i
  pairwise : Pairwise fun i j =>
    Disjoint (walkVertices (contacts i).connector) (walkVertices (contacts j).connector)
  avoids_returns : ∀ i s, Disjoint (walkVertices (contacts i).connector) (walkVertices (R.path s))
  hubs_off_open : ∀ e, Disjoint (range hubs) (walkVertices (L.path e))
  hubs_off_returns : ∀ s, Disjoint (range hubs) (walkVertices (R.path s))

variable {L : OpenLadder G} {R : LadderReturns L} {hubs : Fin 2 ↪ V}
variable (M : Marks L R hubs)

include M in
theorem Marks.hubs_off_closed (e : LadderEdge) :
    Disjoint (range hubs) (R.ClosedCover e) := by
  apply Set.disjoint_left.mpr
  rintro x hx (⟨p, _, hp⟩ | ⟨s, _, hp⟩)
  · exact Set.disjoint_left.mp (M.hubs_off_open p) hx hp
  · exact Set.disjoint_left.mp (M.hubs_off_returns s) hx hp

theorem Marks.off_closed {i : Fin 52} {e : LadderEdge} {x : V}
    (hx : x ∈ (M.contacts i).connector.support) (hne : x ≠ (M.contacts i).mark) :
    x ∉ R.ClosedCover e := by
  rintro (⟨p, _, hp⟩ | ⟨s, _, hp⟩)
  · exact (M.contacts i).avoids p x hx hne hp
  · exact Set.disjoint_left.mp (M.avoids_returns i s) hx hp

theorem LadderReturns.ordinary_carrier_covered (R : LadderReturns L)
    (h : ∀ s, R.pairing s = s) {x : V} (hx : x ∈ (R.ordinarySubdivision h).carrier.verts) :
    ∃ e, x ∈ R.ClosedCover e := by
  rw [LadderSubdivision.carrier, Subgraph.verts_iSup] at hx
  obtain ⟨e, he⟩ := Set.mem_iUnion.mp hx
  have hx := ((R.ordinarySubdivision h).path e).mem_verts_toSubgraph.mp he
  rw [LadderReturns.ordinarySubdivision, Walk.support_copy] at hx
  exact ⟨e, R.closedPath_covered e hx⟩

namespace MarkedContact

variable {i : Fin 52}

theorem prefix_owned (C : MarkedContact L hubs i) (hn : ¬ C.connector.Nil)
    {x : V} (hx : x ∈ C.connector.dropLast.support) :
    x ∈ C.connector.support ∧ x ≠ C.mark := by
  have hsplit := C.connector.support_dropLast_concat hn
  constructor
  · rw [← hsplit]
    exact List.mem_append_left _ hx
  · have hn := C.isPath.support_nodup
    rw [← hsplit] at hn
    intro hz
    exact List.disjoint_of_nodup_append hn hx (by simp [hz])

theorem rayInterior (C : MarkedContact L hubs i) (h : ∀ s, R.pairing s = s) :
    C.mark ∈ (R.ordinarySubdivision h).interior (OrdinaryPinwheel.markedRung i) := by
  refine ⟨?_, C.mark_near, C.mark_far⟩
  change C.mark ∈ ((R.ordinarySubdivision h).path (.rung (markIndex i))).support
  rw [LadderReturns.ordinarySubdivision, Walk.support_copy]
  exact C.mark_mem

end MarkedContact

noncomputable def Marks.ordinaryContact (h : ∀ s, R.pairing s = s) (i : Fin 52) :
    OrdinaryPinwheel.RungContact (R.ordinarySubdivision h) hubs i := by
  classical
  let C := M.contacts i
  by_cases hn : C.connector.Nil
  · exact .direct C.mark (C.rayInterior h) (fun a => hn.eq ▸ C.commonAdj a)
  · let K := C.connector.dropLast.toSubgraph
    have hK : Disjoint K.verts ((R.ordinarySubdivision h).carrier.verts ∪ range hubs) := by
      refine Set.disjoint_left.mpr (fun x hx hy => ?_)
      have he := C.prefix_owned hn (C.connector.dropLast.mem_verts_toSubgraph.mp hx)
      rcases hy with hy | hy
      · obtain ⟨e, he'⟩ := R.ordinary_carrier_covered h hy
        exact M.off_closed he.1 he.2 he'
      · exact Set.disjoint_left.mp C.avoids_hubs he.1 hy
    exact .shared C.mark (C.rayInterior h) K C.connector.dropLast.toSubgraph_connected hK
      (fun _ => C.common) (fun _ => C.connector.dropLast.start_mem_verts_toSubgraph)
      C.commonAdj C.connector.penultimate C.connector.dropLast.end_mem_verts_toSubgraph
      (C.connector.adj_penultimate hn).symm

theorem Marks.ordinaryContact_core_subset (h : ∀ s, R.pairing s = s) (i : Fin 52) :
    (M.ordinaryContact h i).core ⊆ walkVertices (M.contacts i).connector := by
  classical
  by_cases hn : (M.contacts i).connector.Nil
  · simp [ordinaryContact, hn, OrdinaryPinwheel.RungContact.core]
  · intro x hx
    simp [ordinaryContact, hn, OrdinaryPinwheel.RungContact.core] at hx
    exact ((M.contacts i).prefix_owned hn (by rwa [Walk.support_dropLast hn])).1

include M in
/-- Norin–Thomas closes the returned ladder in the straight-pairing
case, with the actual connected exterior links of the marked rungs. -/
theorem Marks.planar_of_straight [Finite V] (nt : OrdinaryPinwheel.NT2016_10_2)
    (hc : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (h : ∀ s, R.pairing s = s) :
    IsPlanar (delete G (range hubs)) := by
  refine OrdinaryPinwheel.planar_delete_of_contacts nt hc hfree (R.ordinarySubdivision h) hubs
    ?_ (M.ordinaryContact h) ?_
  · refine Set.disjoint_left.mpr (fun x hx hy => ?_)
    obtain ⟨e, he⟩ := R.ordinary_carrier_covered h hy
    exact Set.disjoint_left.mp (M.hubs_off_closed e) hx he
  · exact fun {_ _} hne => (M.pairwise hne).mono (M.ordinaryContact_core_subset h _)
      (M.ordinaryContact_core_subset h _)

end OffsidePinwheel
end Paper2
