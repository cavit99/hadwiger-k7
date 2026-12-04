module

public import Paper2.ExtNT2016.BridgeRegions

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

private theorem left_foot_cells (S : LadderSubdivision G) {s : Fin 2} {i j : Fin 104}
    {x : V} (hx : x ∈ (S.path (.rim s i)).support) (hne : x ≠ S.vertex (s, i + 1))
    (h : x ∈ (LadderFace.cell j).boundary S) : j = i ∨ j + 1 = i := by
  by_cases he : x = S.vertex (s, i)
  · subst x
    exact ((cell_face_at_branch S s j i).mp h).imp Eq.symm Eq.symm
  · exact Or.inl ((face_at_interior S (e := .rim s i) ⟨hx, he, hne⟩ _).mp h)

private theorem right_foot_cells (S : LadderSubdivision G) {s : Fin 2} {i j : Fin 104}
    {x : V} (hx : x ∈ (S.path (.rim s (i + 1))).support)
    (hne : x ≠ S.vertex (s, i + 1)) (h : x ∈ (LadderFace.cell j).boundary S) :
    j = i + 1 ∨ j = i + 1 + 1 := by
  by_cases he : x = S.vertex (s, i + 1 + 1)
  · subst x
    rcases (cell_face_at_branch S s j (i + 1 + 1)).mp h with h | h
    · exact Or.inr h.symm
    · exact Or.inl (add_right_cancel h.symm)
  · exact Or.inl ((face_at_interior S (e := .rim s (i + 1)) ⟨hx, hne, he⟩ _).mp h)

private theorem rung_foot_cells (S : LadderSubdivision G) {i j : Fin 104} {x : V}
    (hx : x ∈ (S.path (.rung (i + 1))).support) (h : x ∈ (LadderFace.cell j).boundary S) :
    j = i ∨ j = i + 1 := by
  have he : i + 1 = j ∨ i + 1 = j + 1 := by
    by_cases h₀ : x = S.vertex (0, i + 1)
    · subst x
      exact (cell_face_at_branch S 0 j (i + 1)).mp h
    by_cases h₁ : x = S.vertex (1, i + 1)
    · subst x
      exact (cell_face_at_branch S 1 j (i + 1)).mp h
    · exact (face_at_interior S (e := .rung (i + 1)) ⟨hx, h₀, h₁⟩ _).mp h
  exact he.symm.imp (fun h => add_right_cancel h.symm) Eq.symm

private theorem outer_cells {i j k : Fin 104}
    (hj : j = i ∨ j + 1 = i) (hk : k = i + 1 ∨ k = i + 1 + 1) :
    j ≠ k ∧ ((j + 1 = k ∨ k + 1 = j) → j = i ∧ k = i + 1) := by
  have hi := i.isLt
  have hj' := j.isLt
  have hk' := k.isLt
  simp only [Fin.ext_iff, Fin.val_add, Fin.val_one] at hj hk ⊢
  omega

/-- Feet on the three incident segments, away from their common centre,
form a local triad. -/
theorem star_feet_not_on_one_face (S : LadderSubdivision G) (s : Fin 2) (i : Fin 104)
    {x y z : V} (hxs : x ∈ (S.path (.rim s i)).support)
    (hys : y ∈ (S.path (.rim s (i + 1))).support) (hzs : z ∈ (S.path (.rung (i + 1))).support)
    (hx : x ≠ S.vertex (s, i + 1)) (hy : y ≠ S.vertex (s, i + 1)) (hz : z ≠ S.vertex (s, i + 1))
    (F : LadderFace) : ¬ (x ∈ F.boundary S ∧ y ∈ F.boundary S ∧ z ∈ F.boundary S) := by
  rintro ⟨hxF, hyF, hzF⟩
  cases F with
  | cell j =>
    exact (outer_cells (left_foot_cells S hxs hx hxF) (right_foot_cells S hys hy hyF)).1 rfl
  | rim t =>
    have hxr : x ∈ (LadderFace.rim s).boundary S := ⟨.rim s i, rfl, hxs⟩
    obtain rfl := common_rim_eq S hxr hxF
    have hzo : z ≠ S.vertex (1 - s, i + 1) := by
      rintro rfl
      have he := (rim_face_at_branch S (1 - s) s (i + 1)).mp hzF
      fin_cases s <;> exact (by decide : ¬ _) he
    have hzi : z ∈ S.interior (.rung (i + 1)) := by
      refine ⟨hzs, ?_, ?_⟩
      · fin_cases s
        · exact hz
        · exact hzo
      · fin_cases s
        · exact hzo
        · exact hz
    exact (face_at_interior S hzi _).mp hzF

/-- A vertex cofacial with each foot of a fixed local triad belongs
to one of the three incident segments at the centre of that triad. -/
theorem cofacial_with_triad_mem_star (S : LadderSubdivision G) (s : Fin 2) (i : Fin 104)
    {x y z w : V} (hxs : x ∈ (S.path (.rim s i)).support)
    (hys : y ∈ (S.path (.rim s (i + 1))).support) (hzs : z ∈ (S.path (.rung (i + 1))).support)
    (hn : ∀ F : LadderFace, ¬ (x ∈ F.boundary S ∧ y ∈ F.boundary S ∧ z ∈ F.boundary S))
    (hx : Cofacial S w x) (hy : Cofacial S w y) (hz : Cofacial S w z) :
    w ∈ (S.path (.rim s i)).support ∨ w ∈ (S.path (.rim s (i + 1))).support ∨
      w ∈ (S.path (.rung (i + 1))).support := by
  have hxr : x ∈ (LadderFace.rim s).boundary S := ⟨.rim s i, rfl, hxs⟩
  have hyr : y ∈ (LadderFace.rim s).boundary S := ⟨.rim s (i + 1), rfl, hys⟩
  have hxc : x ≠ S.vertex (s, i + 1) := by
    rintro rfl
    exact hn (.cell (i + 1)) ⟨(cell_face_at_branch S s (i + 1) (i + 1)).mpr (Or.inl rfl),
      ⟨.rim s (i + 1), rfl, hys⟩, ⟨.rung (i + 1), Or.inl rfl, hzs⟩⟩
  have hyc : y ≠ S.vertex (s, i + 1) := by
    rintro rfl
    exact hn (.cell i) ⟨⟨.rim s i, rfl, hxs⟩,
      (cell_face_at_branch S s i (i + 1)).mpr (Or.inr rfl), ⟨.rung (i + 1), Or.inr rfl, hzs⟩⟩
  have hzr : z ∉ (LadderFace.rim s).boundary S := fun h => hn (.rim s) ⟨hxr, hyr, h⟩
  by_cases hwr : w ∈ (LadderFace.rim s).boundary S
  · obtain ⟨F, hwF, hzF⟩ := hz
    cases F with
    | rim t =>
      obtain rfl := common_rim_eq S hwr hwF
      exact (hzr hzF).elim
    | cell j =>
      rcases rung_foot_cells S hzs hzF with hji | hji
      · rw [hji] at hwF
        exact Or.inl (show w ∈ {a | a ∈ (S.path (.rim s i)).support} from
          rim_cell_inter S s i ▸ ⟨hwr, hwF⟩)
      · rw [hji] at hwF
        exact Or.inr (Or.inl (show w ∈ {a | a ∈ (S.path (.rim s (i + 1))).support} from
          rim_cell_inter S s (i + 1) ▸ ⟨hwr, hwF⟩))
  · obtain ⟨J, hwJ, hxJ⟩ := hx
    obtain ⟨K, hwK, hyK⟩ := hy
    cases J with
    | rim t =>
      obtain rfl := common_rim_eq S hxr hxJ
      exact (hwr hwJ).elim
    | cell j =>
      cases K with
      | rim t =>
        obtain rfl := common_rim_eq S hyr hyK
        exact (hwr hwK).elim
      | cell k =>
        obtain ⟨hne, close⟩ := outer_cells (left_foot_cells S hxs hxc hxJ)
          (right_foot_cells S hys hyc hyK)
        obtain ⟨hji, hki⟩ := close (common_cell_consecutive S hne hwJ hwK)
        rw [hji] at hwJ
        rw [hki] at hwK
        exact Or.inr (Or.inr (show w ∈ {a | a ∈ (S.path (.rung (i + 1))).support} from
          consecutive_cell_inter S i ▸ ⟨hwJ, hwK⟩))

/-- If a bridge has no jump and its feet include a local triad, every
attachment of the bridge lies on the same three incident segments. -/
theorem local_triad_contains_all_feet (S : LadderSubdivision G) (A : Set V)
    (hco : ∀ x ∈ A, ∀ y ∈ A, Cofacial S x y) (h : LocalTriadFeet S A) :
    ∃ (s : Fin 2) (i : Fin 104), ∀ w ∈ A,
      w ∈ (S.path (.rim s i)).support ∨ w ∈ (S.path (.rim s (i + 1))).support ∨
        w ∈ (S.path (.rung (i + 1))).support := by
  obtain ⟨s, i, x, y, z, hx, hy, hz, hxs, hys, hzs, hn⟩ := h
  exact ⟨s, i, fun w hw => cofacial_with_triad_mem_star S s i hxs hys hzs hn
    (hco w hw x hx) (hco w hw y hy) (hco w hw z hz)⟩

end Paper2.ExtNT2016
