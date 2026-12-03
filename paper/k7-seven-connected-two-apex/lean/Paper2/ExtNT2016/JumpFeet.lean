module

public import Paper2.ExtNT2016.BridgeRegions
public import Paper2.ExtNT2016.CutPinwheel

/-! Noncofacial feet of a ladder jump can be assigned to opposite rims
at nonconsecutive columns. The assignment records the chosen end of
each supporting segment so its contraction can retain the foot. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

/-- Distinct columns that are separated by an intervening column in
both directions around the circular ladder. -/
def JumpColumnsFar (i j : Fin 104) : Prop :=
  i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i

theorem JumpColumnsFar.symm {i j : Fin 104} (h : JumpColumnsFar i j) : JumpColumnsFar j i :=
  ⟨Ne.symm h.1, h.2.2, h.2.1⟩

private def adjacentOrEqual (i j : Fin 104) : Prop :=
  i = j ∨ i + 1 = j ∨ j + 1 = i

private theorem far_iff_not_near (i j : Fin 104) :
    JumpColumnsFar i j ↔ ¬ adjacentOrEqual i j := by
  simp [JumpColumnsFar, adjacentOrEqual, not_or]

private theorem not_next_eq (i : Fin 104) : i + 1 ≠ i :=
  fun h => LadderEdge.ends_ne (.rim 0 i) (congrArg (Prod.mk 0) h.symm)

private theorem not_next_next_eq (i : Fin 104) : (i + 1) + 1 ≠ i := by
  intro h
  have he := congrArg Fin.val h
  simp only [Fin.val_add, Fin.val_one] at he
  have := i.isLt
  omega

private theorem near_consecutive (x i : Fin 104)
    (h₁ : adjacentOrEqual x i) (h₂ : adjacentOrEqual x (i + 1)) : x = i ∨ x = i + 1 := by
  rcases h₁ with h | h | h
  · exact Or.inl h
  · rcases h₂ with h' | h' | h'
    · exact Or.inr h'
    · exact Or.inl (add_right_cancel h')
    · have he := congrArg Fin.val h
      have he' := congrArg Fin.val h'
      simp only [Fin.val_add, Fin.val_one] at he he'
      have := x.isLt
      have := i.isLt
      omega
  · exact Or.inr h.symm

private def rimColumn (i : Fin 104) (b : Bool) : Fin 104 :=
  if b then i + 1 else i

private theorem rim_end (s : Fin 2) (i : Fin 104) (b : Bool) :
    segmentEnd (.rim s i) b = (s, rimColumn i b) := by cases b <;> rfl

private theorem far_from_rim_end {x i : Fin 104} (h₀ : x ≠ i) (h₁ : x ≠ i + 1) :
    ∃ b : Bool, JumpColumnsFar x (rimColumn i b) := by
  classical
  by_cases h : adjacentOrEqual x i
  · refine ⟨true, (far_iff_not_near _ _).mpr ?_⟩
    intro h'
    exact (near_consecutive x i h h').elim h₀ h₁
  · exact ⟨false, (far_iff_not_near _ _).mpr h⟩

private theorem far_rim_ends {i j : Fin 104} (hne : i ≠ j) :
    ∃ a b : Bool, JumpColumnsFar (rimColumn i a) (rimColumn j b) := by
  classical
  by_contra! h
  have hn (a b : Bool) : adjacentOrEqual (rimColumn i a) (rimColumn j b) :=
    Classical.byContradiction (fun hnear => h a b ((far_iff_not_near _ _).mpr hnear))
  have h₀ : i = j ∨ i = j + 1 := near_consecutive i j (hn false false) (hn false true)
  have h₁ : i + 1 = j ∨ i + 1 = j + 1 := near_consecutive (i + 1) j (hn true false) (hn true true)
  obtain rfl := h₀.resolve_left hne
  exact h₁.elim (not_next_next_eq j) (not_next_eq (j + 1))

private theorem opposite_rung_end (s : Fin 2) (i : Fin 104) :
    ∃ b : Bool, s ≠ (segmentEnd (.rung i) b).1 ∧ (segmentEnd (.rung i) b).2 = i := by
  fin_cases s
  · exact ⟨true, by change (0 : Fin 2) ≠ 1; decide, rfl⟩
  · exact ⟨false, by change (1 : Fin 2) ≠ 0; decide, rfl⟩

variable {V : Type} {G : SimpleGraph V}

/-- Ownership of a foot by one branch vertex. An internal foot keeps the
identity of its supporting segment and the chosen end of that segment. -/
inductive JumpFootChoice (S : LadderSubdivision G) (x : V) where
  | branch (w : LadderVertex) (atVertex : x = S.vertex w)
  | segment (e : LadderEdge) (finish : Bool) (inside : x ∈ S.interior e)

namespace JumpFootChoice

variable {S : LadderSubdivision G} {x : V}

def label : JumpFootChoice S x → LadderVertex
  | .branch w _ => w
  | .segment e b _ => segmentEnd e b

def support : JumpFootChoice S x → Option LadderEdge
  | .branch _ _ => none
  | .segment e _ _ => some e

theorem interior_of_support (A : JumpFootChoice S x) {e : LadderEdge} (h : A.support = some e) :
    x ∈ S.interior e := by
  cases A with
  | branch _ _ => cases h
  | segment f b hx =>
    have he : f = e := Option.some.inj h
    exact he ▸ hx

/-- An internal foot has a position strictly between the end indices
in its original oriented segment. -/
theorem exists_segment_position (A : JumpFootChoice S x) {e : LadderEdge} (h : A.support = some e) :
    ∃ j : ℕ, 0 < j ∧ j < (S.path e).length ∧ (S.path e).getVert j = x := by
  have hx := A.interior_of_support h
  obtain ⟨j, he, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hx.1
  have hzero : j ≠ 0 := by
    rintro rfl
    exact hx.2.1 (he.symm.trans (S.path e).getVert_zero)
  have hlast : j ≠ (S.path e).length := by
    intro hl
    exact hx.2.2 (he.symm.trans (hl ▸ (S.path e).getVert_length))
  exact ⟨j, Nat.pos_of_ne_zero hzero, lt_of_le_of_ne hj hlast, he⟩

end JumpFootChoice

structure RailJumpFeet (S : LadderSubdivision G) (u v : V) where
  first : JumpFootChoice S u
  second : JumpFootChoice S v
  opposite : first.label.1 ≠ second.label.1
  separate : JumpColumnsFar first.label.2 second.label.2

namespace RailJumpFeet

variable {S : LadderSubdivision G} {u v : V}

def symm (A : RailJumpFeet S u v) : RailJumpFeet S v u :=
  ⟨A.second, A.first, Ne.symm A.opposite, A.separate.symm⟩

theorem distinct_supports (A : RailJumpFeet S u v) (hn : ¬ Cofacial S u v) {e : LadderEdge}
    (hu : A.first.support = some e) (hv : A.second.support = some e) : False := by
  have hi := A.first.interior_of_support hu
  have hj := A.second.interior_of_support hv
  cases e with
  | rim s i => exact hn ⟨.rim s, ⟨.rim s i, rfl, hi.1⟩, ⟨.rim s i, rfl, hj.1⟩⟩
  | rung i => exact hn ⟨.cell i, ⟨.rung i, Or.inl rfl, hi.1⟩, ⟨.rung i, Or.inl rfl, hj.1⟩⟩

end RailJumpFeet

private theorem cofacial_swap {S : LadderSubdivision G} {x y : V} (h : Cofacial S x y) :
    Cofacial S y x := by
  obtain ⟨F, hx, hy⟩ := h
  exact ⟨F, hy, hx⟩

private theorem branches_foot (S : LadderSubdivision G) (s t : Fin 2) (i j : Fin 104)
    (hn : ¬ Cofacial S (S.vertex (s, i)) (S.vertex (t, j))) :
    Nonempty (RailJumpFeet S (S.vertex (s, i)) (S.vertex (t, j))) := by
  refine ⟨⟨.branch _ rfl, .branch _ rfl, ?_, (far_iff_not_near i j).mpr ?_⟩⟩
  · rintro rfl
    exact hn ⟨.rim s, (rim_face_at_branch S s s i).mpr rfl, (rim_face_at_branch S s s j).mpr rfl⟩
  · rintro (rfl | h | h)
    · exact hn ⟨.cell i, (cell_face_at_branch S s i i).mpr (Or.inl rfl),
        (cell_face_at_branch S t i i).mpr (Or.inl rfl)⟩
    · exact hn ⟨.cell i, (cell_face_at_branch S s i i).mpr (Or.inl rfl),
        (cell_face_at_branch S t i j).mpr (Or.inr h.symm)⟩
    · exact hn ⟨.cell j, (cell_face_at_branch S s j i).mpr (Or.inr h.symm),
        (cell_face_at_branch S t j j).mpr (Or.inl rfl)⟩

private theorem branch_rim_foot (S : LadderSubdivision G) (s t : Fin 2) (i j : Fin 104)
    {y : V} (hy : y ∈ S.interior (.rim t j)) (hn : ¬ Cofacial S (S.vertex (s, i)) y) :
    Nonempty (RailJumpFeet S (S.vertex (s, i)) y) := by
  have hside : s ≠ t := by
    rintro rfl
    exact hn ⟨.rim s, (rim_face_at_branch S s s i).mpr rfl, ⟨.rim s j, rfl, hy.1⟩⟩
  have hcols : ¬ (i = j ∨ i = j + 1) :=
    fun he => hn ⟨.cell j, (cell_face_at_branch S s j i).mpr he, ⟨.rim t j, rfl, hy.1⟩⟩
  obtain ⟨b, hb⟩ := far_from_rim_end (fun he => hcols (Or.inl he)) (fun he => hcols (Or.inr he))
  refine ⟨⟨.branch _ rfl, .segment (.rim t j) b hy, ?_, ?_⟩⟩
  · change s ≠ (segmentEnd (.rim t j) b).1
    rwa [rim_end]
  · change JumpColumnsFar i (segmentEnd (.rim t j) b).2
    rwa [rim_end]

private theorem branch_rung_foot (S : LadderSubdivision G) (s : Fin 2) (i j : Fin 104)
    {y : V} (hy : y ∈ S.interior (.rung j)) (hn : ¬ Cofacial S (S.vertex (s, i)) y) :
    Nonempty (RailJumpFeet S (S.vertex (s, i)) y) := by
  have hf : JumpColumnsFar i j := (far_iff_not_near i j).mpr (by
    rintro (rfl | h | h)
    · exact hn ⟨.cell i, (cell_face_at_branch S s i i).mpr (Or.inl rfl), ⟨.rung i, Or.inl rfl, hy.1⟩⟩
    · exact hn ⟨.cell i, (cell_face_at_branch S s i i).mpr (Or.inl rfl), ⟨.rung j, Or.inr h.symm, hy.1⟩⟩
    · exact hn ⟨.cell j, (cell_face_at_branch S s j i).mpr (Or.inr h.symm), ⟨.rung j, Or.inl rfl, hy.1⟩⟩)
  obtain ⟨b, hb, hc⟩ := opposite_rung_end s j
  refine ⟨⟨.branch _ rfl, .segment (.rung j) b hy, hb, ?_⟩⟩
  change JumpColumnsFar i (segmentEnd (.rung j) b).2
  rwa [hc]

private theorem rim_rim_foot (S : LadderSubdivision G) (s t : Fin 2) (i j : Fin 104)
    {x y : V} (hx : x ∈ S.interior (.rim s i)) (hy : y ∈ S.interior (.rim t j))
    (hn : ¬ Cofacial S x y) : Nonempty (RailJumpFeet S x y) := by
  have hside : s ≠ t :=
    fun he => hn ⟨.rim s, ⟨.rim s i, rfl, hx.1⟩, ⟨.rim t j, he, hy.1⟩⟩
  have hcol : i ≠ j :=
    fun he => hn ⟨.cell i, ⟨.rim s i, rfl, hx.1⟩, ⟨.rim t j, he, hy.1⟩⟩
  obtain ⟨a, b, hab⟩ := far_rim_ends hcol
  refine ⟨⟨.segment (.rim s i) a hx, .segment (.rim t j) b hy, ?_, ?_⟩⟩
  · change (segmentEnd (.rim s i) a).1 ≠ (segmentEnd (.rim t j) b).1
    rwa [rim_end, rim_end]
  · change JumpColumnsFar (segmentEnd (.rim s i) a).2 (segmentEnd (.rim t j) b).2
    rwa [rim_end, rim_end]

private theorem rim_rung_foot (S : LadderSubdivision G) (s : Fin 2) (i j : Fin 104)
    {x y : V} (hx : x ∈ S.interior (.rim s i)) (hy : y ∈ S.interior (.rung j))
    (hn : ¬ Cofacial S x y) : Nonempty (RailJumpFeet S x y) := by
  have hj : ¬ (j = i ∨ j = i + 1) :=
    fun he => hn ⟨.cell i, ⟨.rim s i, rfl, hx.1⟩, ⟨.rung j, he, hy.1⟩⟩
  obtain ⟨a, ha⟩ := far_from_rim_end (fun he => hj (Or.inl he)) (fun he => hj (Or.inr he))
  obtain ⟨b, hb, hc⟩ := opposite_rung_end s j
  refine ⟨⟨.segment (.rim s i) a hx, .segment (.rung j) b hy, ?_, ?_⟩⟩
  · change (segmentEnd (.rim s i) a).1 ≠ (segmentEnd (.rung j) b).1
    rwa [rim_end]
  · change JumpColumnsFar (segmentEnd (.rim s i) a).2 (segmentEnd (.rung j) b).2
    rw [rim_end, hc]
    exact ha.symm

private theorem rungs_foot (S : LadderSubdivision G) (i j : Fin 104)
    {x y : V} (hx : x ∈ S.interior (.rung i)) (hy : y ∈ S.interior (.rung j))
    (hn : ¬ Cofacial S x y) : Nonempty (RailJumpFeet S x y) := by
  refine ⟨⟨.segment (.rung i) false hx, .segment (.rung j) true hy,
    by change (0 : Fin 2) ≠ 1; decide, (far_iff_not_near i j).mpr ?_⟩⟩
  rintro (rfl | h | h)
  · exact hn ⟨.cell i, ⟨.rung i, Or.inl rfl, hx.1⟩, ⟨.rung i, Or.inl rfl, hy.1⟩⟩
  · exact hn ⟨.cell i, ⟨.rung i, Or.inl rfl, hx.1⟩, ⟨.rung j, Or.inr h.symm, hy.1⟩⟩
  · exact hn ⟨.cell j, ⟨.rung i, Or.inr h.symm, hx.1⟩, ⟨.rung j, Or.inl rfl, hy.1⟩⟩

theorem exists_railJumpFeet (S : LadderSubdivision G) {u v : V}
    (hu : u ∈ S.carrier.verts) (hv : v ∈ S.carrier.verts) (hn : ¬ Cofacial S u v) :
    Nonempty (RailJumpFeet S u v) := by
  have inv : ¬ Cofacial S v u := fun h => hn (cofacial_swap h)
  rcases carrier_vertex_or_interior S hu with ⟨⟨s, i⟩, rfl⟩ | ⟨e, he⟩
  · rcases carrier_vertex_or_interior S hv with ⟨⟨t, j⟩, rfl⟩ | ⟨f, hf⟩
    · exact branches_foot S s t i j hn
    · cases f with
      | rim t j => exact branch_rim_foot S s t i j hf hn
      | rung j => exact branch_rung_foot S s i j hf hn
  · rcases carrier_vertex_or_interior S hv with ⟨⟨t, j⟩, rfl⟩ | ⟨f, hf⟩
    · cases e with
      | rim s i => exact (branch_rim_foot S t s j i he inv).map RailJumpFeet.symm
      | rung i => exact (branch_rung_foot S t j i he inv).map RailJumpFeet.symm
    · cases e with
      | rim s i =>
        cases f with
        | rim t j => exact rim_rim_foot S s t i j he hf hn
        | rung j => exact rim_rung_foot S s i j he hf hn
      | rung i =>
        cases f with
        | rim s j => exact (rim_rung_foot S s j i hf he inv).map RailJumpFeet.symm
        | rung j => exact rungs_foot S i j he hf hn

theorem exists_railJump_path (S : LadderSubdivision G) (h : LadderJump S) :
    ∃ u v, (¬ Cofacial S u v) ∧ Nonempty (OffLadderPath S u v × RailJumpFeet S u v) := by
  obtain ⟨u, v, hn, ⟨P⟩⟩ := exists_path_of_jump S h
  obtain ⟨A⟩ := exists_railJumpFeet S P.start_mem P.end_mem hn
  exact ⟨u, v, hn, ⟨⟨P, A⟩⟩⟩

end Paper2.ExtNT2016
