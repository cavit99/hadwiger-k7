module

public import Paper2.ExtNT2016.FullCast
public import Paper2.ExtNT2016.PinwheelMinor

/-! A united cast supplies the extra edge between vanes in the proof
of Norin–Thomas (9.9), arXiv:1402.1999v3. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

/-- A connector between different vanes can be shortened until its
prefix avoids the branch sets of every other vane. -/
private theorem shortest_exterior_connector (M : FeasibleMould S hubs)
    (kept : Set (Fin 52)) (B : ∀ i : kept, VaneBag M i.val)
    (h : ∃ i j : kept, i ≠ j ∧ ∃ u ∈ (B i).verts, ∃ v ∈ (B j).verts,
      ∃ p : G.Walk u v, {x | x ∈ p.support} ⊆ (S.carrier.verts ∪ range hubs)ᶜ) :
    ∃ i j : kept, i ≠ j ∧ IsMinor (pinwheelWithVaneChord kept i j) G := by
  classical
  let T := S.carrier.verts ∪ range hubs
  let P (n : ℕ) := ∃ i j : kept, i ≠ j ∧ ∃ u ∈ (B i).verts, ∃ v ∈ (B j).verts,
    ∃ p : G.Walk u v, p.length = n ∧ {x | x ∈ p.support} ⊆ Tᶜ
  have hex : ∃ n, P n := by
    obtain ⟨i, j, hij, u, hu, v, hv, p, hp⟩ := h
    exact ⟨p.length, i, j, hij, u, hu, v, hv, p, rfl, hp⟩
  obtain ⟨i, j, hij, u, hu, v, hv, p, hlen, hp⟩ := Nat.find_spec hex
  have hn : ¬ p.Nil := by
    intro hnil
    have hne : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    exact Set.disjoint_left.1 (vaneRegions_disjoint M hne)
      ((B i).located hu) ((B j).located (hnil.eq.symm ▸ hv))
  let D : Set V := {x | x ∈ p.dropLast.support}
  have hD : D ⊆ Tᶜ := fun _ hx => hp ((p.isSubwalk_take _).support_subset hx)
  refine ⟨i, j, hij, chord_minor_of_connector M kept B i j
    p.dropLast.connected_induce_support hD ⟨u, hu, p.dropLast.start_mem_support⟩ ?_
    ⟨p.penultimate, p.dropLast.end_mem_support, v, hv, p.adj_penultimate hn⟩⟩
  intro k hik
  apply Set.disjoint_left.2
  intro x hx hk
  obtain ⟨m, hm, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have hlt : m < p.length := by
    rw [Walk.length_dropLast] at hle
    have hpos : 0 < p.length := Nat.pos_of_ne_zero (fun h => hn (Walk.length_eq_zero_iff.mp h))
    omega
  have hshort : P (p.take m).length :=
    ⟨i, k, hik.symm, u, hu, p.getVert m,
      (p.getVert_dropLast hlt ▸ hm).symm ▸ hk,
      p.take m, rfl, fun _ hy => hp ((p.isSubwalk_take m).support_subset hy)⟩
  have hmin := Nat.find_min' hex hshort
  rw [← hlen, p.take_length, min_eq_left hlt.le] at hmin
  exact hlt.not_ge hmin

/-- The united alternative gives a pinwheel minor with every vane
retained and an extra edge between two distinct vanes. -/
theorem exists_vaneChord_minor_of_united (M : FeasibleMould S hubs) (h : United M) :
    ∃ i j : (univ : Set (Fin 52)), i ≠ j ∧
      IsMinor (pinwheelWithVaneChord univ i j) G := by
  classical
  let B (i : (univ : Set (Fin 52))) := Classical.choice (exists_vaneBag M i.val)
  obtain ⟨C, i, j, hij, a, b, ⟨u, huLink, huC⟩, ⟨v, hvLink, hvC⟩⟩ := h
  obtain ⟨q⟩ := (componentVerts_connected C).preconnected ⟨u, huC⟩ ⟨v, hvC⟩
  let f : G.induce (componentVerts C) →g G := (Embedding.induce _).toHom
  apply shortest_exterior_connector M univ B
  refine ⟨⟨i, trivial⟩, ⟨j, trivial⟩, fun he => hij (congrArg Subtype.val he),
    u, (B _).exterior ⟨componentVerts_outside C huC, a, huLink⟩,
    v, (B _).exterior ⟨componentVerts_outside C hvC, b, hvLink⟩, q.map f, ?_⟩
  intro x hx
  change x ∈ (q.map f).support at hx
  rw [Walk.support_map] at hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact componentVerts_outside C y.property

end Paper2.ExtNT2016
