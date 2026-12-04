module

public import Paper2.Surfaces.KleinRays
public import Paper2.Surfaces.MeshRouting

/-! Complete the two Koman templates by reserving the edges or paths missing
from their drawings. -/

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph Set

variable {U V : Type} {H J : SimpleGraph U} {G : SimpleGraph V}

private theorem contact_as_path (M : MinorModel H G) {i j : U} (h : H.Adj i j) :
    ∃ P : ConnectingPath G (M.bag i) (M.bag j), P.interior = ∅ := by
  obtain ⟨x, hx, y, hy, hxy⟩ := M.contact h
  let w : G.Walk x y := .cons hxy .nil
  have hw : w.IsPath := by
    rw [Walk.isPath_def]
    simp [w, hxy.ne]
  refine ⟨⟨x, y, hx, hy, w, hw⟩, Set.eq_empty_iff_forall_notMem.2 ?_⟩
  rintro v ⟨hv, h₁, h₂⟩
  change v ∈ w.support at hv
  simp [w, h₁, h₂] at hv

/-- Add prescribed new contacts to an existing model. Existing contacts are
realised by single-edge paths, so they use no additional vertices. -/
theorem minor_of_add_routes [LinearOrder U] (M : MinorModel H G)
    (P : ∀ ⦃i j⦄, i < j → J.Adj i j → ¬ H.Adj i j → ConnectingPath G (M.bag i) (M.bag j))
    (hClean : ∀ ⦃i j⦄ (hij : i < j) (h : J.Adj i j) (h' : ¬ H.Adj i j) k,
      Disjoint (P hij h h').interior (M.bag k))
    (hIndependent : ∀ ⦃i j k l⦄ (hij : i < j) (hkl : k < l)
      (h : J.Adj i j) (g : J.Adj k l) (h' : ¬ H.Adj i j) (g' : ¬ H.Adj k l),
      i ≠ k → Disjoint (P hij h h').interior (P hkl g g').interior) :
    ∃ N : MinorModel J G, ∀ i, M.bag i ⊆ N.bag i := by
  classical
  let path : ∀ ⦃i j⦄, i < j → J.Adj i j → ConnectingPath G (M.bag i) (M.bag j) :=
    fun i j hij h => if h' : H.Adj i j then (contact_as_path M h').choose else P hij h h'
  have old {i j} (hij : i < j) (h : J.Adj i j) (h' : H.Adj i j) :
      (path hij h).interior = ∅ := by
    simpa [path, h'] using (contact_as_path M h').choose_spec
  let R : RoutedModel J G := {
    region := M.bag
    connected := M.connected
    disjoint := M.disjoint
    path := path
    clean := by
      intro i j hij h k
      by_cases h' : H.Adj i j
      · rw [old hij h h']
        exact empty_disjoint _
      · simpa [path, h'] using hClean hij h h' k
    independent := by
      intro i j k l hij hkl h g hik
      by_cases h' : H.Adj i j
      · rw [old hij h h']
        exact empty_disjoint _
      by_cases g' : H.Adj k l
      · rw [old hkl g g']
        exact disjoint_empty _
      simpa [path, h', g'] using hIndependent hij hkl h g h' g' hik }
  exact ⟨R.toMinorModel, fun _ => subset_union_left⟩

/-- A jump between the two marked bags completes the far-jump certificate. -/
theorem k7_of_klein_jump (M : MinorModel kleinMissing G)
    (x y : V) (hx : x ∈ M.bag 0) (hy : y ∈ M.bag 1) (hxy : G.Adj x y) :
    HasK7Minor G := by
  have forward (i j : Fin 7) (hij : i < j) :
      ∃ x ∈ M.bag i, ∃ y ∈ M.bag j, G.Adj x y := by
    by_cases h : (i, j) = (0, 1)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨x, hx, y, hy, hxy⟩
    · exact M.contact ⟨hij.ne, Or.inl ⟨hij, h⟩⟩
  refine ⟨{ bag := M.bag, connected := M.connected, disjoint := M.disjoint, contact := ?_ }⟩
  intro i j h
  rcases lt_or_gt_of_ne h.ne with hij | hji
  · exact forward i j hij
  · obtain ⟨a, ha, b, hb, hab⟩ := forward j i hji
    exact ⟨b, hb, a, ha, hab.symm⟩

private theorem klein_new_contact (i j : Fin 11) (hij : i < j)
    (h : kleinCutCompleted.Adj i j) (h' : ¬ kleinCut.Adj i j) :
    (i, j) = (7, 9) ∨ (i, j) = (8, 10) := by
  obtain ⟨_, he | he⟩ := h
  · rcases he with he | he
    · exact (h' ⟨hij.ne, Or.inl he⟩).elim
    · simpa using he
  · rcases he with he | he
    · exact (h' ⟨hij.ne, Or.inr he⟩).elim
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with he | he <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      · exact ((by decide : ¬ ((9 : Fin 11) < 7)) hij).elim
      · exact ((by decide : ¬ ((10 : Fin 11) < 8)) hij).elim

/-- Finish the cut-open certificate by trimming the two reserved paths at
their last and first terminal contacts. -/
theorem k7_of_klein_crossing (M : MinorModel kleinCut G)
    (P : ConnectingPath G (M.bag 7) (M.bag 9))
    (Q : ConnectingPath G (M.bag 8) (M.bag 10))
    (hP : ∀ k, k ≠ 7 → k ≠ 9 → Disjoint {x | x ∈ P.walk.support} (M.bag k))
    (hQ : ∀ k, k ≠ 8 → k ≠ 10 → Disjoint {x | x ∈ Q.walk.support} (M.bag k))
    (hPQ : Disjoint {x | x ∈ P.walk.support} {x | x ∈ Q.walk.support}) :
    HasK7Minor G := by
  obtain ⟨p, hs, h₇, h₉⟩ := ConnectingPath.trim_to_contacts P
  obtain ⟨q, ht, h₈, h₁₀⟩ := ConnectingPath.trim_to_contacts Q
  have hp k : Disjoint p.interior (M.bag k) := by
    by_cases h : k = 7
    · exact h.symm ▸ h₇
    by_cases h' : k = 9
    · exact h'.symm ▸ h₉
    exact (hP k h h').mono_left (fun x hx => hs x hx.1)
  have hq k : Disjoint q.interior (M.bag k) := by
    by_cases h : k = 8
    · exact h.symm ▸ h₈
    by_cases h' : k = 10
    · exact h'.symm ▸ h₁₀
    exact (hQ k h h').mono_left (fun x hx => ht x hx.1)
  have hpq : Disjoint p.interior q.interior :=
    hPQ.mono (fun x hx => hs x hx.1) (fun x hx => ht x hx.1)
  let T : ∀ ⦃i j⦄, i < j → kleinCutCompleted.Adj i j → ¬ kleinCut.Adj i j →
      ConnectingPath G (M.bag i) (M.bag j) := by
    intro i j hij h h'
    exact if he : (i, j) = (7, 9) then
      (Prod.mk.inj he).1.symm ▸ (Prod.mk.inj he).2.symm ▸ p
    else
      let e := (klein_new_contact i j hij h h').resolve_left he
      (Prod.mk.inj e).1.symm ▸ (Prod.mk.inj e).2.symm ▸ q
  have hne : ((8, 10) : Fin 11 × Fin 11) ≠ (7, 9) := by decide
  obtain ⟨N, _⟩ := minor_of_add_routes M T
    (by
      intro i j hij h h' k
      rcases klein_new_contact i j hij h h' with he | he <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      · simpa [T] using hp k
      · simpa only [T, dite_eq_right hne] using hq k)
    (by
      intro i j k l hij hkl h g h' g' hik
      rcases klein_new_contact i j hij h h' with he | he <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he <;>
        rcases klein_new_contact k l hkl g g' with he | he <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      · exact (hik rfl).elim
      · simpa only [T, dite_eq_left rfl, dite_eq_right hne] using hpq
      · simpa only [T, dite_eq_left rfl, dite_eq_right hne] using hpq.symm
      · exact (hik rfl).elim)
  exact ⟨kleinCutCompletedModel.comp N⟩

end Paper2.Surfaces
