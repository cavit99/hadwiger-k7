module

public import Paper2.HandoffSequence
public import Paper2.LadderRails
public import Paper2.SectionLocality

@[expose] public section

namespace Paper2.Handoff

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {q n : ℕ}

/-- Alternating windows for crossings and contacts. A whole grouped
section can be left between consecutive windows. -/
structure SectionSchedule (F : ReturnFrame q (n + 1)) where
  left : Fin 15 → Fin (n + 1)
  right : Fin 15 → Fin (n + 1)
  innerLeft : ∀ i, F.innerLeft < left i
  innerRight : ∀ i, right i < F.innerRight
  width : ∀ i, left i < right i
  separated : ∀ ⦃i j⦄, i < j → right i < left j

def gateWindow (k : Fin 7) : Fin 15 := ⟨2 * k.val + 1, by have := k.isLt; omega⟩

def contactWindow (k : Fin 8) : Fin 15 := ⟨2 * k.val, by have := k.isLt; omega⟩

namespace SectionSchedule

variable {F : ReturnFrame q (n + 1)} (S : SectionSchedule F)

theorem gate_before_contact {i : Fin 7} {j : Fin 8} (h : i.val < j.val) :
    S.right (gateWindow i) < S.left (contactWindow j) :=
  S.separated (show 2 * i.val + 1 < 2 * j.val by omega)

theorem contact_before_gate {i : Fin 8} {j : Fin 7} (h : i.val ≤ j.val) :
    S.right (contactWindow i) < S.left (gateWindow j) :=
  S.separated (show 2 * i.val < 2 * j.val + 1 by omega)

theorem disjoint_windows (D : RailDecomp G q (n + 1)) (hom : D.Homogeneous) :
    Pairwise fun i j => Disjoint
      (D.cuts.slab (S.left i) (S.right i) \ D.stationaryVertices)
      (D.cuts.slab (S.left j) (S.right j) \ D.stationaryVertices) := by
  intro i j h
  have aux {i j : Fin 15} (hij : i < j) : Disjoint
      (D.cuts.slab (S.left i) (S.right i) \ D.stationaryVertices)
      (D.cuts.slab (S.left j) (S.right j) \ D.stationaryVertices) :=
    RailDecomp.slabs_inter_disjoint_off_stationary hom (S.separated hij)
  rcases lt_or_gt_of_ne h with hij | hij
  · exact aux hij
  · exact (aux hij).symm

end SectionSchedule

/-- Two exterior return paths with their two possible pairings and an
explicit support bound. -/
structure TwoReturns (G : SimpleGraph V) (first last : Fin 2 → V) (retained : Set V) where
  crossed : Bool
  path : ∀ r, G.Walk (first r) (last (returnSide crossed r))
  isPath : ∀ r, (path r).IsPath
  disjoint : Pairwise fun r s => Disjoint (walkVertices (path r)) (walkVertices (path s))
  in_retained : ∀ r, walkVertices (path r) ⊆ retained

theorem TwoReturns.avoids_ports {first last : Fin 2 → V} {retained : Set V}
    (R : TwoReturns G first last retained) (r : Fin 2) {x : V}
    (hx : x ∈ (R.path r).support) (hf : x ≠ first r) (hl : x ≠ last (returnSide R.crossed r)) :
    x ∉ range first ∪ range last := by
  rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
  · by_cases h : r = s
    · exact hf (congrArg first h.symm)
    · exact Set.disjoint_left.1 (R.disjoint h) hx (R.path s).start_mem_support
  · have hs : returnSide R.crossed (returnSide R.crossed s) = s := by
      cases R.crossed <;> simp [returnSide]
    let t := returnSide R.crossed s
    by_cases h : r = t
    · exact hl (by rw [h]; exact (congrArg last hs).symm)
    · have hm : last s ∈ (R.path t).support := by
        have hm := (R.path t).end_mem_support
        exact (congrArg (fun i => last i ∈ (R.path t).support) hs).mp hm
      exact Set.disjoint_left.1 (R.disjoint h) hx hm

theorem twoReturns_of_frame [Finite V] (D : RailDecomp G q (n + 1))
    (F : ReturnFrame q (n + 1)) (hG : IsSevenConnected G) (hom : D.Homogeneous)
    (ρ : Fin 2 ↪ Fin q) {held : Set (Fin q)} {deleted : Set V}
    (held_moving : held ⊆ D.movingRails) (selected : range ρ ⊆ held)
    (deleted_stationary : deleted ⊆ D.stationaryVertices) (budget : deleted.ncard + held.ncard + 2 ≤ 7) :
    Nonempty (TwoReturns G (D.contact F.innerLeft ∘ ρ) (D.contact F.innerRight ∘ ρ)
      (F.retainedVertices D held (range ρ) deleted)) := by
  let A := F.nominatedVertices D (range ρ) false
  let B := F.nominatedVertices D (range ρ) true
  have hnom : (range ρ).ncard = 2 := by rw [ncard_range_of_injective ρ.injective, Nat.card_fin]
  obtain ⟨P, hP⟩ := F.linkage_exact hG hom held_moving selected hnom deleted_stationary budget
  have eq_range (s : Bool) : F.nominatedVertices D (range ρ) s = range (D.contact (F.inside s) ∘ ρ) := by
    rw [ReturnFrame.nominatedVertices, range_comp]
  have inj (s : Bool) : Function.Injective (D.contact (F.inside s) ∘ ρ) :=
    (D.contact_injective (F.inside s)).comp ρ.injective
  have hs (s : Bool) : (F.nominatedVertices D (range ρ) s).ncard = 2 := by
    rw [eq_range, ncard_range_of_injective (inj s), Nat.card_fin]
  obtain ⟨ha, hb⟩ := linkage_saturates hP (hs false) (hs true)
  let a : Fin 2 ≃ A := Equiv.ofBijective _ ha
  let b : Fin 2 ≃ B := Equiv.ofBijective _ hb
  let C (s : Bool) : Fin 2 ≃ F.nominatedVertices D (range ρ) s :=
    Equiv.ofBijective (fun i => ⟨D.contact (F.inside s) (ρ i), ⟨ρ i, ⟨i, rfl⟩, rfl⟩⟩)
      ⟨fun _ _ h => inj s (congrArg Subtype.val h), fun x => by
        have hx : x.val ∈ range (D.contact (F.inside s) ∘ ρ) :=
          (Set.ext_iff.mp (eq_range s) x.val).mp x.2
        obtain ⟨i, hi⟩ := hx
        exact ⟨i, Subtype.ext hi⟩⟩
  let index := (C false).trans a.symm
  let pairing := index.trans (b.trans (C true).symm)
  have hleft (s : Fin 2) : (P (index s)).first = D.contact F.innerLeft (ρ s) :=
    congrArg Subtype.val (a.apply_symm_apply (C false s))
  have hright (s : Fin 2) : (P (index s)).last = D.contact F.innerRight (ρ (pairing s)) :=
    (congrArg Subtype.val ((C true).apply_symm_apply (b (index s)))).symm
  have pairing_eq : ∃ crossed : Bool, ∀ s, pairing s = returnSide crossed s := by
    rcases OffsidePinwheel.pairing_straight_or_swapped pairing with hp | hp
    · exact ⟨false, hp⟩
    · refine ⟨true, fun s => ?_⟩
      have other (i j : Fin 2) : i ≠ j → i = j.rev := by revert i j; decide
      exact other _ _ (hp s)
  obtain ⟨crossed, hp⟩ := pairing_eq
  let ret (s : Fin 2) : G.Walk (D.contact F.innerLeft (ρ s))
      (D.contact F.innerRight (ρ (returnSide crossed s))) :=
    ((P (index s)).walk.mapLe F.returnSupportGraph_le).copy (hleft s) (by rw [hright, hp])
  have supp (s : Fin 2) : (ret s).support = (P (index s)).walk.support := by simp [ret]
  refine ⟨⟨crossed, ret, fun s => ?_, ?_, ?_⟩⟩
  · simpa [ret] using (P (index s)).isPath.mapLe F.returnSupportGraph_le
  · intro s t hst
    simpa only [walkVertices, supp] using hP (fun h => hst (index.injective h))
  · intro s x hx
    change x ∈ (ret s).support at hx
    rw [supp] at hx
    have nn : ¬ (P (index s)).walk.Nil := by
      intro h
      obtain ⟨r, hr, hrx⟩ := (P (index s)).first_mem
      obtain ⟨t, _, hty⟩ := (P (index s)).last_mem
      have he : D.contact F.innerLeft r = D.contact F.innerRight t :=
        hrx.trans (h.eq.trans hty.symm)
      by_cases hrt : r = t
      · subst t
        exact RailDecomp.neq_of_not_stationary hom (F.before_middle.trans F.after_middle)
          (held_moving (selected hr)) he
      · exact Set.disjoint_left.1 (D.route_disjoint F.middleOrder F.middleOrder hrt)
          (D.route F.middleOrder r).start_mem_support
          ((congrArg (fun v => v ∈ (D.route F.middleOrder t).support) he).mpr
            (D.route F.middleOrder t).end_mem_support)
    obtain ⟨e, he, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil nn).mp hx
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    exact ((P (index s)).walk.edges_subset_edgeSet he).1.2.1

end Paper2.Handoff
