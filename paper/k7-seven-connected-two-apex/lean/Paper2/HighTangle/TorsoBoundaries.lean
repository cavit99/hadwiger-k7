module

public import Paper2.HighTangle.TorsoReduction
import Paper2.HighTangle.AnnularPocket

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

private theorem reach_map_of_adj_or_eq {X Y : Type} {H : SimpleGraph X} {K : SimpleGraph Y}
    (f : X → Y) (hmap : ∀ x y, H.Adj x y → f x = f y ∨ K.Adj (f x) (f y))
    {x y : X} (h : H.Reachable x y) : K.Reachable (f x) (f y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.rfl
  | cons e _ ih =>
    rcases hmap _ _ e with h | h
    · exact h.symm ▸ ih
    · exact h.reachable.trans ih

/-- The bound on the attachment sets of discarded components is preserved
under consecutive clique completions. A component meeting the retained side
projects into one component of the completed side outside the final anchors. -/
theorem small_boundary_of_successive_completions [Finite V] {D S : Set V}
    (hsep : boundary G D ⊆ S) {k : ℕ} (hS : S.ncard ≤ k) (Y : Set ↥(Dᶜ))
    (hY : ∀ C : (delete (completeAdhesion G Dᶜ S) Y).ConnectedComponent,
      (boundary (completeAdhesion G Dᶜ S) (componentVertices C)).ncard ≤ k)
    (C : (delete G (Subtype.val '' Y)).ConnectedComponent) :
    (boundary G (componentVertices C)).ncard ≤ k := by
  classical
  let U := componentVertices C
  let Q := completeAdhesion G Dᶜ S
  let K := delete Q Y
  have hUY : Disjoint U (Subtype.val '' Y) := by
    refine Set.disjoint_left.2 ?_
    rintro x ⟨u, _, rfl⟩ hx
    exact u.2 hx
  by_cases hU : U ⊆ D
  · have hb : boundary G U ⊆ S := by
      intro v hv
      have hvY := componentVertices_boundary_subset C hv
      obtain ⟨v', _, rfl⟩ := hvY
      obtain ⟨_, u, hu, e⟩ := hv
      exact hsep ⟨v'.2, u, hU hu, e⟩
    exact (ncard_le_ncard hb).trans hS
  have hkeep : (U \ D).Nonempty := Set.not_subset.1 hU
  have hroot : ∃ r : V, r ∈ U ∧ r ∉ D ∧ ((U ∩ D).Nonempty → r ∈ S) := by
    by_cases hm : (U ∩ D).Nonempty
    · obtain ⟨r, hr, hrD⟩ := boundary_meets_connected_set
        (componentVertices_connected C) hm hkeep
      exact ⟨r, hr, hrD.1, fun _ => hsep hrD⟩
    · obtain ⟨r, hr, hrD⟩ := hkeep
      exact ⟨r, hr, hrD, fun h => (hm h).elim⟩
  obtain ⟨r, hr, hrD, hrs⟩ := hroot
  let root : ↥(Dᶜ) := ⟨r, hrD⟩
  let f (u : U) : ↥(Dᶜ) := if hu : u.val ∉ D then ⟨u.val, hu⟩ else root
  have hkept {u : U} (hu : u.val ∉ D) : f u = ⟨u.val, hu⟩ := dite_eq_left hu
  have hremoved {u : U} (hu : u.val ∈ D) : f u = root := dite_eq_right (not_not_intro hu)
  have hout (u : U) : f u ∉ Y := by
    by_cases hu : u.val ∈ D
    · rw [hremoved hu]
      exact fun h => Set.disjoint_left.1 hUY hr ⟨root, h, rfl⟩
    · rw [hkept hu]
      exact fun h => Set.disjoint_left.1 hUY u.2 ⟨⟨u.val, hu⟩, h, rfl⟩
  let f' (u : U) : ↥(Yᶜ) := ⟨f u, hout u⟩
  have hproj {u v : U} (h : (G.induce U).Adj u v) :
      f' u = f' v ∨ K.Adj (f' u) (f' v) := by
    by_cases he : f u = f v
    · exact Or.inl (Subtype.ext he)
    refine Or.inr ⟨he, ?_⟩
    change G.Adj (f u).val (f v).val ∨ (f u).val ∈ S ∧ (f v).val ∈ S
    by_cases hu : u.val ∈ D
    · by_cases hv : v.val ∈ D
      · exact (he ((hremoved hu).trans (hremoved hv).symm)).elim
      · rw [hremoved hu, hkept hv]
        exact Or.inr ⟨hrs ⟨u.val, u.2, hu⟩, hsep ⟨hv, u.val, hu, h.symm⟩⟩
    · by_cases hv : v.val ∈ D
      · rw [hkept hu, hremoved hv]
        exact Or.inr ⟨hsep ⟨hu, v.val, hv, h⟩, hrs ⟨v.val, v.2, hv⟩⟩
      · rw [hkept hu, hkept hv]
        exact Or.inl h
  let L := K.connectedComponentMk (f' ⟨r, hr⟩)
  have hL (u : U) : f' u ∈ L.supp :=
    ConnectedComponent.sound (reach_map_of_adj_or_eq f' (fun _ _ h => hproj h)
      ((componentVertices_connected C).preconnected u ⟨r, hr⟩))
  have hb : boundary G U ⊆ Subtype.val '' boundary Q (componentVertices L) := by
    intro v hv
    obtain ⟨v', hvY, rfl⟩ := componentVertices_boundary_subset C hv
    obtain ⟨_, u, hu, e⟩ := hv
    let u' : U := ⟨u, hu⟩
    have hm : f u' ∈ componentVertices L := ⟨f' u', hL u', rfl⟩
    have hvnot : v' ∉ componentVertices L := by
      rintro ⟨z, _, hz⟩
      exact z.2 (hz.symm ▸ hvY)
    have hadj : Q.Adj v' (f u') := by
      refine ⟨fun h => hvnot (h.symm ▸ hm), ?_⟩
      by_cases huD : u ∈ D
      · rw [hremoved huD]
        exact Or.inr ⟨hsep ⟨v'.2, u, huD, e⟩, hrs ⟨u, hu, huD⟩⟩
      · rw [hkept huD]
        exact Or.inl e
    exact ⟨v', ⟨hvnot, f u', hm, hadj⟩, rfl⟩
  have hle := ncard_le_ncard hb
  rw [ncard_image_of_injective _ Subtype.val_injective] at hle
  exact hle.trans (hY L)

end Paper2.HighTangle
