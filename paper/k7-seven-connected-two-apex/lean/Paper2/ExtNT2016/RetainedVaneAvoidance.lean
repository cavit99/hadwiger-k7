module

public import Paper2.ExtNT2016.CutPinwheel
public import Paper2.ExtNT2016.RetainedVaneChord

/-! Reserve exterior paths when only the retained vane bags are given. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}
  {kept : Set (Fin 52)}

private abbrev vaneVertex (i : kept) : PinwheelVertex kept := .inr (.inl i)

theorem RetainedVanes.bag_disjoint_exterior (B : RetainedVanes S hubs kept) (C : SegmentCuts S kept)
    {D : Set V} (hD : D ⊆ (S.carrier.verts ∪ range hubs)ᶜ)
    (h : ∀ i : kept, Disjoint D (B.verts i)) (v : PinwheelVertex kept) :
    Disjoint D (B.bag C v) := by
  rcases v with v | (i | a)
  · exact Set.disjoint_left.mpr fun _ hx hy => hD hx (Or.inl (cutRailBag_subset C v hy))
  · exact h i
  · exact Set.disjoint_left.mpr fun _ hx hy => hD hx (Or.inr ⟨a, hy.symm⟩)

private theorem exterior_connector_gives_vaneChord (B : RetainedVanes S hubs kept)
    (h : ∃ i j : kept, i ≠ j ∧ ∃ u ∈ B.verts i, ∃ v ∈ B.verts j,
      ∃ p : G.Walk u v, {x | x ∈ p.support} ⊆ (S.carrier.verts ∪ range hubs)ᶜ) :
    ∃ i j : kept, i ≠ j ∧ IsMinor (pinwheelWithVaneChord kept i j) G := by
  classical
  let C : SegmentCuts S kept := fun e => ⟨0, Nat.pos_of_ne_zero (fun h =>
    segment_not_nil S e.val (Walk.length_eq_zero_iff.mp h))⟩
  let K := (S.carrier.verts ∪ range hubs)ᶜ
  let P (n : ℕ) := ∃ i j : kept, i ≠ j ∧ ∃ u ∈ B.verts i, ∃ v ∈ B.verts j,
    ∃ p : G.Walk u v, p.length = n ∧ {x | x ∈ p.support} ⊆ K
  have hex : ∃ n, P n := by
    obtain ⟨i, j, hij, u, hu, v, hv, p, hp⟩ := h
    exact ⟨p.length, i, j, hij, u, hu, v, hv, p, rfl, hp⟩
  obtain ⟨i, j, hij, u, hu, v, hv, p, hn, hp⟩ := Nat.find_spec hex
  have hnil : ¬ p.Nil := fun hn => Set.disjoint_left.mp (B.separated hij) hu (hn.eq.symm ▸ hv)
  let D : Set V := {x | x ∈ p.dropLast.support}
  have hD : D ⊆ K := fun _ hx => hp ((p.isSubwalk_take _).support_subset hx)
  have havoids (k : kept) (hik : i ≠ k) : Disjoint D (B.verts k) := by
    apply Set.disjoint_left.mpr
    intro x hx hk
    obtain ⟨m, hm, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    have hlt : m < p.length := by
      rw [Walk.length_dropLast] at hle
      have := Nat.pos_of_ne_zero (fun he => hnil (Walk.length_eq_zero_iff.mp he))
      omega
    have hshort : P (p.take m).length :=
      ⟨i, k, hik, u, hu, p.getVert m, (p.getVert_dropLast hlt ▸ hm).symm ▸ hk,
        p.take m, rfl, fun _ hy => hp ((p.isSubwalk_take m).support_subset hy)⟩
    have hmin := Nat.find_min' hex hshort
    rw [← hn, p.take_length, min_eq_left hlt.le] at hmin
    exact hlt.not_ge hmin
  let N := B.toMinorModel C
  have hdisj (w : PinwheelVertex kept) (hw : w ≠ vaneVertex i) : Disjoint D (N.bag w) := by
    rw [RetainedVanes.toMinorModel_bag]
    rcases w with w | (k | a)
    · exact Set.disjoint_left.mpr fun _ hx hy => hD hx (Or.inl (cutRailBag_subset C w hy))
    · exact havoids k (fun he => hw (congrArg vaneVertex he.symm))
    · exact Set.disjoint_left.mpr fun _ hx hy => hD hx (Or.inr ⟨a, hy.symm⟩)
  have hi : u ∈ N.bag (vaneVertex i) := by rw [RetainedVanes.toMinorModel_bag]; exact hu
  have hj : v ∈ N.bag (vaneVertex j) := by rw [RetainedVanes.toMinorModel_bag]; exact hv
  obtain ⟨N', _, _⟩ := exists_minorModel_with_edge N (vaneVertex i) (vaneVertex j)
    p.dropLast.connected_induce_support ⟨u, hi, p.dropLast.start_mem_support⟩
    (fun w hw => hdisj w hw)
    ⟨p.penultimate, p.dropLast.end_mem_support, v, hj, p.adj_penultimate hnil⟩
  exact ⟨i, j, hij, ⟨N'⟩⟩

/-- In a seven-clique-minor-free host with at most one prior omission,
each connected exterior set meets at most one retained vane bag.
Consequently a family of such sets can be reserved by one omission each. -/
theorem exists_omitted_retained_vanes (B : RetainedVanes S hubs kept) (hkept : keptᶜ.ncard ≤ 1)
    (hfree : ¬ HasK7Minor G) {n : ℕ} (D : Fin n → Set V)
    (hD : ∀ k, D k ⊆ (S.carrier.verts ∪ range hubs)ᶜ)
    (hc : ∀ k, (D k).Nonempty → (G.induce (D k)).Connected) :
    ∃ avoided : Finset kept, avoided.card ≤ n ∧ ∀ i ∉ avoided, ∀ k, Disjoint (D k) (B.verts i) := by
  classical
  let : Fintype kept := Fintype.ofFinite _
  let hits (k : Fin n) := Finset.univ.filter fun i : kept => (D k ∩ B.verts i).Nonempty
  have hb (k : Fin n) : (hits k).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    by_contra hij
    obtain ⟨u, huD, hu⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨v, hvD, hv⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨p⟩ := (hc k ⟨u, huD⟩).preconnected ⟨u, huD⟩ ⟨v, hvD⟩
    let f : G.induce (D k) →g G := (Embedding.induce _).toHom
    have hP : ∃ p : G.Walk u v, {x | x ∈ p.support} ⊆ (S.carrier.verts ∪ range hubs)ᶜ := by
      refine ⟨p.map f, fun x hx => ?_⟩
      change x ∈ (p.map f).support at hx
      rw [Walk.support_map] at hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact hD k y.property
    obtain ⟨i', j', hij', hJ⟩ := exterior_connector_gives_vaneChord B ⟨i, j, hij, u, hu, v, hv, hP⟩
    exact hfree ((hasK7Minor_of_retained_vaneChord i' j' hij' hkept).trans hJ)
  refine ⟨Finset.univ.biUnion hits, ?_, ?_⟩
  · simpa using Finset.card_biUnion_le_card_mul Finset.univ hits 1 (fun k _ => hb k)
  · intro i hi k
    exact Set.disjoint_left.mpr fun x hx hx' => hi (Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨Finset.mem_univ i, x, hx, hx'⟩⟩)

end Paper2.ExtNT2016
