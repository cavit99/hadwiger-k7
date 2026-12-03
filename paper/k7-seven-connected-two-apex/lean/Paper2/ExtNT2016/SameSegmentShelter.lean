module

public import Paper2.ExtNT2016.SameSegmentSplice
public import Paper2.ExtNT2016.TriadEscape
import Paper2.ExtNT2016.FreeCell

/-! The three-vertex-cut connector for the fixed-leg sheltered
interval of Norin–Thomas (8.2). -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

/-- A tripod with its three consecutive feet given as positions on
the directed segment, and its fourth foot outside that segment. -/
structure SameSegmentTripod (S : LadderSubdivision G) (e : LadderEdge) (rev : Bool) (d : V) where
  left : Fin ((directedPath S (e, rev)).length + 1)
  middle : Fin ((directedPath S (e, rev)).length + 1)
  right : Fin ((directedPath S (e, rev)).length + 1)
  left_lt : left < middle
  right_lt : middle < right
  first : OffLadderPath S ((directedPath S (e, rev)).getVert left.val)
    ((directedPath S (e, rev)).getVert right.val)
  second : OffLadderPath S ((directedPath S (e, rev)).getVert middle.val) d
  outside_foot : d ∉ segmentVerts S e
  disjoint : Disjoint {x | x ∈ first.walk.support} {x | x ∈ second.walk.support}
  link : SameSegmentTripodLink first second

namespace SameSegmentTripod

variable {e : LadderEdge} {rev : Bool} {d : V}

def shelters (T : SameSegmentTripod S e rev d) (j : ℕ) : Prop :=
  T.left.val < j ∧ j < T.right.val

theorem link_finish_mem_second (T : SameSegmentTripod S e rev d) :
    T.link.finish ∈ T.second.walk.support :=
  T.link.on_second.elim And.left (fun he => he.symm ▸ T.second.walk.end_mem_support)

noncomputable def leg (T : SameSegmentTripod S e rev d) : G.Walk T.link.finish d := by
  classical
  exact T.second.walk.dropUntil _ T.link_finish_mem_second

noncomputable def secondPrefix (T : SameSegmentTripod S e rev d) :
    G.Walk ((directedPath S (e, rev)).getVert T.middle.val) T.link.finish := by
  classical
  exact T.second.walk.takeUntil _ T.link_finish_mem_second

/-- The tripod paths up to the contact with the fixed leg. -/
def shelterCore (T : SameSegmentTripod S e rev d) : Set V :=
  {x | x ∈ T.first.walk.support ∨ x ∈ T.secondPrefix.support ∨ x ∈ T.link.walk.support}

private theorem on_segment (j : ℕ) : (directedPath S (e, rev)).getVert j ∈ segmentVerts S e := by
  cases rev with
  | false => exact (S.path e).getVert_mem_support _
  | true =>
    change (S.path e).reverse.getVert j ∈ (S.path e).support
    rw [Walk.getVert_reverse]
    exact (S.path e).getVert_mem_support _

theorem shelterCore_carrier_feet (T : SameSegmentTripod S e rev d) {x : V}
    (hx : x ∈ T.shelterCore) (hS : x ∈ S.carrier.verts) :
    x = (directedPath S (e, rev)).getVert T.left.val ∨
      x = (directedPath S (e, rev)).getVert T.middle.val ∨
      x = (directedPath S (e, rev)).getVert T.right.val ∨ x = T.link.finish := by
  classical
  rcases hx with hxP | hxQ | hxR
  · by_cases h : x = (directedPath S (e, rev)).getVert T.left.val
    · exact Or.inl h
    · by_cases h' : x = (directedPath S (e, rev)).getVert T.right.val
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact (T.first.internal_off x hxP h h' hS).elim
  · have hsub := T.second.walk.support_takeUntil_subset_support T.link_finish_mem_second hxQ
    by_cases h : x = (directedPath S (e, rev)).getVert T.middle.val
    · exact Or.inr (Or.inl h)
    · by_cases h' : x = d
      · refine Or.inr (Or.inr (Or.inr ?_))
        subst x
        by_contra hne
        exact Walk.endpoint_notMem_support_takeUntil T.second.isPath T.link_finish_mem_second hne hxQ
      · exact (T.second.internal_off x hsub h h' hS).elim
  · refine Or.inr (Or.inr (Or.inr ?_))
    by_contra h
    exact T.link.avoids_carrier x hxR h hS

theorem shelterCore_carrier (T : SameSegmentTripod S e rev d) {x : V}
    (hx : x ∈ T.shelterCore) (hS : x ∈ S.carrier.verts) :
    x ∈ segmentVerts S e ∨ x = T.link.finish := by
  rcases T.shelterCore_carrier_feet hx hS with h | h | h | h
  · exact Or.inl (h.symm ▸ on_segment _)
  · exact Or.inl (h.symm ▸ on_segment _)
  · exact Or.inl (h.symm ▸ on_segment _)
  · exact Or.inr h

theorem same_leg_start (T U : SameSegmentTripod S e rev d) (he : U.leg.support = T.leg.support) :
    U.link.finish = T.link.finish := by
  have hhead {u v : V} (W : G.Walk u v) : W.support.head? = some u := by
    rw [List.head?_eq_some_head W.support_ne_nil, W.head_support]
  have hh := congrArg List.head? he
  rw [hhead, hhead, Option.some.injEq] at hh
  exact hh

theorem shelterCore_meets_leg (T : SameSegmentTripod S e rev d) {x : V}
    (hx : x ∈ T.shelterCore) (hL : x ∈ T.leg.support) : x = T.link.finish := by
  classical
  have hsub := T.second.walk.support_dropUntil_subset_support T.link_finish_mem_second hL
  rcases hx with hxP | hxQ | hxR
  · exact (Set.disjoint_left.mp T.disjoint hxP hsub).elim
  · by_contra h
    have hW : (T.secondPrefix.append T.leg).IsPath := by
      change ((T.second.walk.takeUntil _ T.link_finish_mem_second).append
        (T.second.walk.dropUntil _ T.link_finish_mem_second)).IsPath
      rw [Walk.take_spec]
      exact T.second.isPath
    exact hW.ne_of_mem_support_of_append h hxQ hL rfl
  · exact T.link.second_contact x hxR hsub

end SameSegmentTripod

/-- The tripod connector found in an allocated face gives a tripod
indexed on the original directed segment, with its patch preserved. -/
theorem exists_sameSegment_tripod_from_cyclic_cross {F : LadderFace}
    {o : Fin (F.boundaryList S).length} (X : SameSegmentCyclicCross S F o)
    (A : FaceAllocation S) (hPatch : X.inPatch A)
    (e : LadderEdge) (rev : Bool)
    (hGet : ∀ j ≤ (directedPath S (e, rev)).length,
      (F.boundaryList S).get (cycleAdvance o j) = (directedPath S (e, rev)).getVert j)
    (hInterval : ∀ j, (F.boundaryList S).get j ∈ segmentVerts S e ↔
      cycleOffset o j ≤ (directedPath S (e, rev)).length)
    (h₀ : X.foot 0 ∈ segmentVerts S e) (h₁ : X.foot 1 ∈ segmentVerts S e)
    (h₂ : X.foot 2 ∈ segmentVerts S e) (h₃ : X.foot 3 ∉ segmentVerts S e)
    (R : SameSegmentTripodLink X.first X.second) :
    ∃ T : SameSegmentTripod S e rev (X.foot 3),
      T.left.val = cycleOffset o (X.q 0) ∧ T.middle.val = cycleOffset o (X.q 1) ∧
        T.right.val = cycleOffset o (X.q 2) ∧
        {x | x ∈ T.first.walk.support} ⊆ A.patchVerts F ∧
        {x | x ∈ T.second.walk.support} ⊆ A.patchVerts F := by
  let p := directedPath S (e, rev)
  let left : Fin (p.length + 1) := ⟨cycleOffset o (X.q 0), Nat.lt_succ_of_le ((hInterval _).mp h₀)⟩
  let middle : Fin (p.length + 1) := ⟨cycleOffset o (X.q 1), Nat.lt_succ_of_le ((hInterval _).mp h₁)⟩
  let right : Fin (p.length + 1) := ⟨cycleOffset o (X.q 2), Nat.lt_succ_of_le ((hInterval _).mp h₂)⟩
  have hindex (i : Fin 4) (hi : cycleOffset o (X.q i) ≤ p.length) :
      p.getVert (cycleOffset o (X.q i)) = X.foot i := by
    have h := hGet _ hi
    rw [cycleAdvance_offset] at h
    exact h.symm
  have ha : p.getVert left.val = X.foot 0 := hindex 0 (Nat.le_of_lt_succ left.isLt)
  have hb : p.getVert middle.val = X.foot 1 := hindex 1 (Nat.le_of_lt_succ middle.isLt)
  have hc : p.getVert right.val = X.foot 2 := hindex 2 (Nat.le_of_lt_succ right.isLt)
  let P : OffLadderPath S (p.getVert left.val) (p.getVert right.val) := ha.symm ▸ hc.symm ▸ X.first
  let Q : OffLadderPath S (p.getVert middle.val) (X.foot 3) :=
    hb.symm ▸ (show OffLadderPath S (X.foot 1) (X.foot 3) from X.second)
  have hP : P.walk.support = X.first.walk.support := X.first.support_transport ha.symm hc.symm
  have hQ : Q.walk.support = X.second.walk.support := X.second.support_transport hb.symm rfl
  have hPi : walkInterior P.walk = walkInterior X.first.walk := by
    ext x
    change (x ∈ P.walk.support ∧ x ≠ p.getVert left.val ∧ x ≠ p.getVert right.val) ↔ _
    rw [hP, ha, hc]
    rfl
  have hQi : walkInterior Q.walk = walkInterior X.second.walk := by
    ext x
    change (x ∈ Q.walk.support ∧ x ≠ p.getVert middle.val ∧ x ≠ X.foot 3) ↔ _
    rw [hQ, hb]
    rfl
  let R' : SameSegmentTripodLink P Q := {
    start := R.start
    finish := R.finish
    on_first := hPi.symm ▸ R.on_first
    on_second := hQi.symm ▸ R.on_second
    walk := R.walk
    isPath := R.isPath
    nontrivial := R.nontrivial
    avoids_carrier := R.avoids_carrier
    first_contact := fun x hx hy => R.first_contact x hx (hP ▸ hy)
    second_contact := fun x hx hy => R.second_contact x hx (hQ ▸ hy)
  }
  have hd : Disjoint {x | x ∈ P.walk.support} {x | x ∈ Q.walk.support} := by
    rw [hP, hQ]
    exact X.disjoint
  let T : SameSegmentTripod S e rev (X.foot 3) :=
    ⟨left, middle, right, X.order (show (0 : Fin 4) < 1 by decide),
      X.order (show (1 : Fin 4) < 2 by decide), P, Q, h₃, hd, R'⟩
  exact ⟨T, rfl, rfl, rfl, fun _ hx => hPatch.1 (hP ▸ hx), fun _ hx => hPatch.2 (hQ ▸ hx)⟩

private theorem exists_sheltered_block {m k : ℕ} (P : ℕ → Prop)
    (hk₀ : 0 < k) (hk₁ : k < m) (hk : P k) (h₀ : ¬ P 0) (hm : ¬ P m) :
    ∃ lo hi, lo < k ∧ k < hi ∧ hi ≤ m ∧ ¬ P lo ∧ ¬ P hi ∧
      ∀ j, lo < j → j < hi → P j := by
  classical
  let Left (a : ℕ) := a ≤ k ∧ ¬ P (k - a)
  let Right (a : ℕ) := k + a ≤ m ∧ ¬ P (k + a)
  have hLeft : ∃ a, Left a := ⟨k, le_rfl, by simpa using h₀⟩
  have hRight : ∃ a, Right a := ⟨m - k, by simpa [Right, Nat.add_sub_of_le hk₁.le] using hm⟩
  let lo := k - Nat.find hLeft
  let hi := k + Nat.find hRight
  have hL := Nat.find_spec hLeft
  have hR := Nat.find_spec hRight
  have hl : Nat.find hLeft ≠ 0 := by
    intro he
    exact hL.2 (by simpa only [he, Nat.sub_zero] using hk)
  have hh : Nat.find hRight ≠ 0 := by
    intro he
    exact hR.2 (by simpa only [he, add_zero] using hk)
  refine ⟨lo, hi, ?_, ?_, hR.1, hL.2, hR.2, ?_⟩
  · exact Nat.sub_lt hk₀ (Nat.pos_of_ne_zero hl)
  · dsimp only [hi]
    omega
  · intro j hj₀ hj₁
    by_contra hn
    by_cases h : j ≤ k
    · have hp : Left (k - j) := ⟨Nat.sub_le .., by
        rwa [show k - (k - j) = j by omega]⟩
      have hmin := Nat.find_min' hLeft hp
      change k - Nat.find hLeft < j at hj₀
      omega
    · have hp : Right (j - k) := by
        change k + (j - k) ≤ m ∧ ¬ P (k + (j - k))
        rw [Nat.add_sub_of_le (Nat.le_of_not_ge h)]
        exact ⟨hj₁.le.trans hR.1, hn⟩
      have hmin := Nat.find_min' hRight hp
      change j < k + Nat.find hRight at hj₁
      omega

/-- A point is sheltered if a tripod with the recorded leg places it
strictly between the two extreme feet. -/
def sameSegmentSheltered {e : LadderEdge} {rev : Bool} {d : V}
    (T : SameSegmentTripod S e rev d) (j : ℕ) : Prop :=
  ∃ U : SameSegmentTripod S e rev d, U.leg.support = T.leg.support ∧ U.shelters j

/-- The interval plus the paths of all tripods with the fixed leg
that shelter any point of the interval. -/
def sameSegmentShelterRegion {e : LadderEdge} {rev : Bool} {d : V}
    (T : SameSegmentTripod S e rev d) (lo hi : ℕ) : Set V :=
  {x | ∃ j, lo ≤ j ∧ j ≤ hi ∧ (directedPath S (e, rev)).getVert j = x} ∪
    {x | ∃ U : SameSegmentTripod S e rev d, U.leg.support = T.leg.support ∧
      (∃ j, lo < j ∧ j < hi ∧ U.shelters j) ∧ x ∈ U.shelterCore}

/-- A ladder vertex on the sheltered shore, away from the cut, lies
strictly inside the span of a tripod with the fixed leg. -/
theorem sameSegment_shelter_carrier_location_in_block {e : LadderEdge} {rev : Bool} {d : V}
    (T : SameSegmentTripod S e rev d) {lo hi : ℕ}
    (hLo : ¬ sameSegmentSheltered T lo) (hHi : ¬ sameSegmentSheltered T hi)
    (hblock : ∀ j, lo < j → j < hi → sameSegmentSheltered T j)
    {x : V} (hx : x ∈ sameSegmentShelterRegion T lo hi) (hxS : x ∈ S.carrier.verts)
    (hLo' : x ≠ (directedPath S (e, rev)).getVert lo)
    (hHi' : x ≠ (directedPath S (e, rev)).getVert hi) (hL : x ≠ T.link.finish) :
    ∃ U : SameSegmentTripod S e rev d, U.leg.support = T.leg.support ∧
      ∃ j, U.shelters j ∧ (directedPath S (e, rev)).getVert j = x ∧ lo < j ∧ j < hi := by
  suffices h : ∃ j, lo ≤ j ∧ j ≤ hi ∧ (directedPath S (e, rev)).getVert j = x by
    obtain ⟨j, hj₀, hj₁, he⟩ := h
    have hlo : lo < j := lt_of_le_of_ne hj₀ (fun h => hLo' (h.symm ▸ he.symm))
    have hhi : j < hi := lt_of_le_of_ne hj₁ (fun h => hHi' (h ▸ he.symm))
    obtain ⟨U, hleg, hspan⟩ := hblock j hlo hhi
    exact ⟨U, hleg, j, hspan, he, hlo, hhi⟩
  rcases hx with h | ⟨U, hleg, ⟨j, hj₀, hj₁, hj⟩, hU⟩
  · exact h
  · have hleft : lo ≤ U.left.val := by
      by_contra! h
      exact hLo ⟨U, hleg, h, hj₀.trans hj.2⟩
    have hright : U.right.val ≤ hi := by
      by_contra! h
      exact hHi ⟨U, hleg, hj.1.trans hj₁, h⟩
    have hLM : U.left.val ≤ U.middle.val := U.left_lt.le
    have hMR : U.middle.val ≤ U.right.val := U.right_lt.le
    rcases U.shelterCore_carrier_feet hU hxS with he | he | he | he
    · exact ⟨U.left.val, hleft, hLM.trans (hMR.trans hright), he.symm⟩
    · exact ⟨U.middle.val, hleft.trans hLM, hMR.trans hright, he.symm⟩
    · exact ⟨U.right.val, hleft.trans (hLM.trans hMR), hright, he.symm⟩
    · exact (hL (he.trans (T.same_leg_start U hleg))).elim

theorem sameSegment_shelter_carrier_location {e : LadderEdge} {rev : Bool} {d : V}
    (T : SameSegmentTripod S e rev d) {lo hi : ℕ}
    (hLo : ¬ sameSegmentSheltered T lo) (hHi : ¬ sameSegmentSheltered T hi)
    (hblock : ∀ j, lo < j → j < hi → sameSegmentSheltered T j)
    {x : V} (hx : x ∈ sameSegmentShelterRegion T lo hi) (hxS : x ∈ S.carrier.verts)
    (hLo' : x ≠ (directedPath S (e, rev)).getVert lo)
    (hHi' : x ≠ (directedPath S (e, rev)).getVert hi) (hL : x ≠ T.link.finish) :
    ∃ U : SameSegmentTripod S e rev d, U.leg.support = T.leg.support ∧
      ∃ j, U.shelters j ∧ (directedPath S (e, rev)).getVert j = x := by
  obtain ⟨U, hleg, j, hspan, he, _, _⟩ :=
    sameSegment_shelter_carrier_location_in_block T hLo hHi hblock hx hxS hLo' hHi' hL
  exact ⟨U, hleg, j, hspan, he⟩

/-- There is a branch vertex away from a given segment and one extra
vertex, since only the two branch ends belong to the segment. -/
theorem branch_outside_segment_and_vertex (S : LadderSubdivision G) (e : LadderEdge) (v : V) :
    ∃ w ∈ S.carrier.verts, w ∉ segmentVerts S e ∧ w ≠ v := by
  classical
  let label (i : Fin 4) : LadderVertex := (0, i.castLE (by decide : 4 ≤ 104))
  have hl : Function.Injective label := fun i j h =>
    Fin.ext (congrArg (fun x : LadderVertex => x.2.val) h)
  let f : Fin 4 ↪ V := ⟨fun i => S.vertex (label i), S.vertex.injective.comp hl⟩
  let E : Finset V := {S.vertex e.start, S.vertex e.finish, v}
  have hE : E.card ≤ 3 := by
    have := Finset.card_singleton v
    have := Finset.card_insert_le (S.vertex e.start) ({S.vertex e.finish, v} : Finset V)
    have := Finset.card_insert_le (S.vertex e.finish) ({v} : Finset V)
    change ({S.vertex e.start, S.vertex e.finish, v} : Finset V).card ≤ 3
    omega
  have he : ∃ i, f i ∉ E := by
    by_contra! h
    have hm : (Finset.univ.map f) ⊆ E := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact h i
    have hcount := Finset.card_le_card hm
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcount
    omega
  obtain ⟨i, hi⟩ := he
  refine ⟨f i, branch_mem_carrier S (label i), ?_, fun h => hi (Finset.mem_insert.mpr (Or.inr
    (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))))⟩
  intro h
  rcases (branch_on_edge S (label i) e).mp h with h₀ | h₁
  · exact hi (Finset.mem_insert.mpr (Or.inl (congrArg S.vertex h₀)))
  · exact hi (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl (congrArg S.vertex h₁)))))

/-- Connectivity gives an escape from a maximal sheltered interval
with a fixed leg, across its two ends and the leg's initial vertex.
The connector avoids the entire old ladder and leg internally. -/
theorem exists_sameSegment_shelter_connector [Finite V] (hG : IsKConnected 4 G)
    {e : LadderEdge} {rev : Bool} {d : V} (T : SameSegmentTripod S e rev d) :
    ∃ lo hi, lo < T.middle.val ∧ T.middle.val < hi ∧ hi ≤ (directedPath S (e, rev)).length ∧
      ¬ sameSegmentSheltered T lo ∧ ¬ sameSegmentSheltered T hi ∧
      (∀ j, lo < j → j < hi → sameSegmentSheltered T j) ∧
      let p := directedPath S (e, rev)
      let X := sameSegmentShelterRegion T lo hi
      let Y := S.carrier.verts ∪ {z | z ∈ T.leg.support}
      let K : Set V := {p.getVert lo, p.getVert hi, T.link.finish}
      ∃ x ∈ X \ K, ∃ y ∈ (Y \ X) \ K, ∃ R : G.Walk x y, R.IsPath ∧
        (∀ z ∈ R.support, z ∉ K) ∧
        ∀ z ∈ R.support, z ≠ x → z ≠ y → z ∉ X ∪ Y := by
  classical
  let p := directedPath S (e, rev)
  have hpos : 0 < T.middle.val := Nat.zero_le T.left.val |>.trans_lt T.left_lt
  have hmid : T.middle.val < T.right.val := T.right_lt
  have hlt : T.middle.val < p.length := hmid.trans_le (Nat.le_of_lt_succ T.right.isLt)
  have hShelter : sameSegmentSheltered T T.middle.val := ⟨T, rfl, T.left_lt, T.right_lt⟩
  have h₀ : ¬ sameSegmentSheltered T 0 := by
    rintro ⟨U, _, h, _⟩
    exact Nat.not_lt_zero _ h
  have hm : ¬ sameSegmentSheltered T p.length := by
    rintro ⟨U, _, _, h⟩
    exact h.not_ge (Nat.le_of_lt_succ U.right.isLt)
  obtain ⟨lo, hi, hLo, hHi, hhi, hLo', hHi', hblock⟩ :=
    exists_sheltered_block (sameSegmentSheltered T) hpos hlt hShelter h₀ hm
  refine ⟨lo, hi, hLo, hHi, hhi, hLo', hHi', hblock, ?_⟩
  let X := sameSegmentShelterRegion T lo hi
  let Y := S.carrier.verts ∪ {z | z ∈ T.leg.support}
  let K : Set V := {p.getVert lo, p.getVert hi, T.link.finish}
  have hK : K.ncard < 4 := by
    have h₁ := Set.ncard_le_ncard (show K ⊆ ↑({p.getVert lo, p.getVert hi, T.link.finish} : Finset V) from by
      intro x hx
      simpa [K, Set.mem_insert_iff, Set.mem_singleton_iff] using hx)
    have h₂ : ({p.getVert lo, p.getVert hi, T.link.finish} : Finset V).card ≤ 3 := by
      have := Finset.card_singleton T.link.finish
      have := Finset.card_insert_le (p.getVert lo) ({p.getVert hi, T.link.finish} : Finset V)
      have := Finset.card_insert_le (p.getVert hi) ({T.link.finish} : Finset V)
      omega
    rw [ncard_coe_finset] at h₁
    omega
  have hPath : p.IsPath := by
    cases rev with
    | false => exact S.isPath e
    | true => exact (S.path e).isPath_reverse_iff.mpr (S.isPath e)
  have hX : (X \ K).Nonempty := by
    refine ⟨p.getVert T.middle.val, Or.inl ⟨T.middle.val, hLo.le, hHi.le, rfl⟩, ?_⟩
    simp only [K, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_⟩
    · exact fun h => hLo.ne' (hPath.getVert_injOn hlt.le (hLo.le.trans hlt.le) h)
    · exact fun h => hHi.ne (hPath.getVert_injOn hlt.le hhi h)
    · intro he
      have hS : p.getVert T.middle.val ∈ S.carrier.verts :=
        segment_subset S e (SameSegmentTripod.on_segment _)
      rcases T.link.on_second with h | h
      · exact T.second.internal_off T.link.finish h.1 h.2.1 h.2.2 (he ▸ hS)
      · exact T.outside_foot (h ▸ he ▸ SameSegmentTripod.on_segment _)
  obtain ⟨w, hw, hwE, hwL⟩ := branch_outside_segment_and_vertex S e T.link.finish
  have hwX : w ∉ X := by
    intro h
    rcases h with ⟨j, _, _, rfl⟩ | ⟨U, hleg, _, hU⟩
    · exact hwE (SameSegmentTripod.on_segment _)
    · exact (U.shelterCore_carrier hU hw).elim hwE
        (fun h => hwL (h.trans (T.same_leg_start U hleg)))
  have hwK : w ∉ K := by
    simp only [K, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun he => hwE (he.symm ▸ SameSegmentTripod.on_segment _),
      fun he => hwE (he.symm ▸ SameSegmentTripod.on_segment _), hwL⟩
  obtain ⟨x, hx, y, hy, R, hR, hRK, hRInt⟩ := exists_short_cut_connector
    (A := X \ K) (B := (Y \ X) \ K) hG hK hX
    ⟨w, ⟨Or.inl hw, hwX⟩, hwK⟩
    (show X \ K ⊆ Kᶜ from fun _ h => h.2) (show (Y \ X) \ K ⊆ Kᶜ from fun _ h => h.2)
  refine ⟨x, hx, y, hy, R, hR, hRK, ?_⟩
  intro z hz hzx hzy hXY
  have hnot := hRK z hz
  apply hRInt z hz hzx hzy
  rcases hXY with hX | hY
  · exact Or.inl ⟨hX, hnot⟩
  · by_cases hX : z ∈ X
    · exact Or.inl ⟨hX, hnot⟩
    · exact Or.inr ⟨⟨hY, hX⟩, hnot⟩

end Paper2.ExtNT2016
