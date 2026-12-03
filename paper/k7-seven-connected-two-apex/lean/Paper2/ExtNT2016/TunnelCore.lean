module

public import Paper2.ExtNT2016.SegmentReroute
public import Paper2.ExtNT2016.LadderFaces

/-! The tunnel reroute exposes a connected exterior set. Its four
attachments include the two ends of the bypassed span and one foot
on each of the two incident faces of the segment. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

/-- The paths of a tunnel that are used after rerouting its segment.
The two paths out of the bypassed span land on its opposite faces. -/
structure TunnelSpan (S : LadderSubdivision G) (Z : Set V) where
  edge : LadderEdge
  left : V
  right : V
  reroute : SegmentBypass S Z edge left right
  firstFace : LadderFace
  secondFace : LadderFace
  faces_ne : firstFace ≠ secondFace
  first_uses : firstFace.uses edge
  second_uses : secondFace.uses edge
  x₂ : V
  y₂ : V
  x₄ : V
  y₄ : V
  x₂_retired : x₂ ∈ walkInterior reroute.middle
  x₄_retired : x₄ ∈ walkInterior reroute.middle
  y₂_first : y₂ ∈ firstFace.boundary S
  y₂_not_second : y₂ ∉ secondFace.boundary S
  y₄_second : y₄ ∈ secondFace.boundary S
  y₄_not_first : y₄ ∉ firstFace.boundary S
  P₂ : G.Walk x₂ y₂
  P₄ : G.Walk x₄ y₄
  P₂_path : P₂.IsPath
  P₄_path : P₄.IsPath
  P₂_off : walkInterior P₂ ⊆ (S.carrier.verts ∪ Z)ᶜ
  P₄_off : walkInterior P₄ ⊆ (S.carrier.verts ∪ Z)ᶜ
  P₂_avoids_bypass : Disjoint (walkInterior P₂) (walkInterior reroute.bypass)
  P₄_avoids_bypass : Disjoint (walkInterior P₄) (walkInterior reroute.bypass)

namespace TunnelSpan

variable {S : LadderSubdivision G} {Z : Set V}

def feet (U : TunnelSpan S Z) : Set V := {U.left, U.right, U.y₂, U.y₄}

def detached (U : TunnelSpan S Z) : Set V :=
  (walkInterior U.reroute.middle ∪ {x | x ∈ U.P₂.dropLast.support}) ∪
    {x | x ∈ U.P₄.dropLast.support}

private theorem middle_on (U : TunnelSpan S Z) :
    {x | x ∈ U.reroute.middle.support} ⊆ segmentVerts S U.edge := by
  intro x hx
  change x ∈ (S.path U.edge).support
  rw [U.reroute.old_eq, Walk.mem_support_append_iff, Walk.mem_support_append_iff]
  exact Or.inl (Or.inr hx)

theorem y₂_off_segment (U : TunnelSpan S Z) : U.y₂ ∉ segmentVerts S U.edge :=
  fun h => U.y₂_not_second ⟨U.edge, U.second_uses, h⟩

theorem y₄_off_segment (U : TunnelSpan S Z) : U.y₄ ∉ segmentVerts S U.edge :=
  fun h => U.y₄_not_first ⟨U.edge, U.first_uses, h⟩

private theorem P₂_nontrivial (U : TunnelSpan S Z) : ¬ U.P₂.Nil :=
  fun h => U.y₂_off_segment (h.eq ▸ U.middle_on U.x₂_retired.1)

private theorem P₄_nontrivial (U : TunnelSpan S Z) : ¬ U.P₄.Nil :=
  fun h => U.y₄_off_segment (h.eq ▸ U.middle_on U.x₄_retired.1)

private theorem adjacency_to_path_interior {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hI : (walkInterior p).Nonempty) :
    (∃ x ∈ walkInterior p, G.Adj u x) ∧ (∃ x ∈ walkInterior p, G.Adj v x) := by
  obtain ⟨x, hx, hxu, hxv⟩ := hI
  obtain ⟨j, hj, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have h0 : j ≠ 0 := fun h => hxu (hj.symm.trans (h ▸ p.getVert_zero))
  have hL : j ≠ p.length := fun h => hxv (hj.symm.trans (h ▸ p.getVert_length))
  have hlen : 1 < p.length := by omega
  have hnil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hi (k : ℕ) (hk : 0 < k) (hk' : k < p.length) : p.getVert k ∈ walkInterior p :=
    ⟨p.getVert_mem_support _, fun h => hk.ne' ((hp.getVert_eq_start_iff hk'.le).mp h),
      fun h => hk'.ne ((hp.getVert_eq_end_iff hk'.le).mp h)⟩
  exact ⟨⟨p.snd, hi 1 (by omega) hlen, p.adj_snd hnil⟩,
    ⟨p.penultimate, hi _ (by omega) (by omega), (p.adj_penultimate hnil).symm⟩⟩

theorem detached_connected (U : TunnelSpan S Z) : (G.induce U.detached).Connected := by
  have hp := U.reroute.old_eq ▸ S.isPath U.edge
  have hM := hp.of_append_left.of_append_right
  have h₀ := walk_interior_connected U.reroute.middle hM
    (fun h => U.reroute.distinct h.eq) ⟨U.x₂, U.x₂_retired⟩
  have h₂ := induce_union_connected h₀.preconnected U.P₂.dropLast.connected_induce_support.preconnected
    ⟨U.x₂, U.x₂_retired, U.P₂.dropLast.start_mem_support⟩
  exact induce_union_connected h₂.preconnected U.P₄.dropLast.connected_induce_support.preconnected
    ⟨U.x₄, Or.inl U.x₄_retired, U.P₄.dropLast.start_mem_support⟩

theorem feet_touch_detached (U : TunnelSpan S Z) :
    ∀ x ∈ U.feet, ∃ y ∈ U.detached, G.Adj x y := by
  have hp := U.reroute.old_eq ▸ S.isPath U.edge
  have hm := adjacency_to_path_interior hp.of_append_left.of_append_right ⟨U.x₂, U.x₂_retired⟩
  intro x hx
  change x = U.left ∨ x = U.right ∨ x = U.y₂ ∨ x = U.y₄ at hx
  rcases hx with rfl | rfl | rfl | rfl
  · obtain ⟨y, hy, hxy⟩ := hm.1
    exact ⟨y, Or.inl (Or.inl hy), hxy⟩
  · obtain ⟨y, hy, hxy⟩ := hm.2
    exact ⟨y, Or.inl (Or.inl hy), hxy⟩
  · exact ⟨U.P₂.penultimate, Or.inl (Or.inr U.P₂.dropLast.end_mem_support),
      (U.P₂.adj_penultimate U.P₂_nontrivial).symm⟩
  · exact ⟨U.P₄.penultimate, Or.inr U.P₄.dropLast.end_mem_support,
      (U.P₄.adj_penultimate U.P₄_nontrivial).symm⟩

theorem boundary_off_segment_iff (U : TunnelSpan S Z) (T : LadderSubdivision G)
    (ho : ∀ f ≠ U.edge, segmentVerts T f = segmentVerts S f)
    (hn : segmentVerts T U.edge = {x | x ∈ U.reroute.replacement.support})
    {x : V} (hx : x ∈ S.carrier.verts) (hx' : x ∉ segmentVerts S U.edge) (F : LadderFace) :
    x ∈ F.boundary T ↔ x ∈ F.boundary S := by
  have hT : x ∉ segmentVerts T U.edge := by
    rw [hn]
    exact fun h => (U.reroute.replacement_subset h).elim hx'
      (fun h' => U.reroute.exterior h' (Or.inl hx))
  constructor
  · rintro ⟨e, he, hs⟩
    have hne : e ≠ U.edge := fun e' => hT (e' ▸ hs)
    exact ⟨e, he, (Set.ext_iff.mp (ho e hne) x).mp hs⟩
  · rintro ⟨e, he, hs⟩
    have hne : e ≠ U.edge := fun e' => hx' (e' ▸ hs)
    exact ⟨e, he, (Set.ext_iff.mp (ho e hne) x).mpr hs⟩

theorem face_uses_of_two_segment_vertices (S : LadderSubdivision G) (e : LadderEdge)
    (F : LadderFace) {x y : V} (hne : x ≠ y) (hx : x ∈ segmentVerts S e)
    (hy : y ∈ segmentVerts S e) (hxF : x ∈ F.boundary S) (hyF : y ∈ F.boundary S) :
    F.uses e := by
  by_cases hxI : x ∈ S.interior e
  · exact (face_at_interior S hxI F).mp hxF
  by_cases hyI : y ∈ S.interior e
  · exact (face_at_interior S hyI F).mp hyF
  have hxE : x = S.vertex e.start ∨ x = S.vertex e.finish := by
    by_contra! h
    exact hxI ⟨hx, h.1, h.2⟩
  have hyE : y = S.vertex e.start ∨ y = S.vertex e.finish := by
    by_contra! h
    exact hyI ⟨hy, h.1, h.2⟩
  have hEnds : S.vertex e.start ∈ F.boundary S ∧ S.vertex e.finish ∈ F.boundary S := by
    rcases hxE with rfl | rfl <;> rcases hyE with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨hxF, hyF⟩
    · exact ⟨hyF, hxF⟩
    · exact (hne rfl).elim
  cases e with
  | rim s i =>
    cases F with
    | rim t => exact (rim_face_at_branch S s t i).mp hEnds.1
    | cell j =>
      have h0 := (cell_face_at_branch S s j i).mp hEnds.1
      have h1 := (cell_face_at_branch S s j (i + 1)).mp hEnds.2
      have hi := i.isLt
      have hj := j.isLt
      change j = i
      simp only [Fin.ext_iff, Fin.val_add, Fin.val_one] at h0 h1 ⊢
      omega
  | rung i =>
    cases F with
    | rim s =>
      exact ((by decide : (0 : Fin 2) ≠ 1)
        (((rim_face_at_branch S 0 s i).mp hEnds.1).symm.trans
          ((rim_face_at_branch S 1 s i).mp hEnds.2))).elim
    | cell j => exact (cell_face_at_branch S 0 j i).mp hEnds.1

private theorem segment_face_options (e : LadderEdge) :
    ∃ A B : LadderFace, ∀ F : LadderFace, F.uses e → F = A ∨ F = B := by
  cases e with
  | rim s i =>
    refine ⟨.rim s, .cell i, ?_⟩
    rintro (t | j) h
    · exact Or.inl (congrArg LadderFace.rim h)
    · exact Or.inr (congrArg LadderFace.cell h)
  | rung i =>
    refine ⟨.cell i, .cell (i - 1), ?_⟩
    rintro (s | j) h
    · exact h.elim
    · rcases h with h | h
      · exact Or.inl (congrArg LadderFace.cell h.symm)
      · exact Or.inr (congrArg LadderFace.cell ((eq_sub_iff_add_eq).mpr h.symm))

private theorem incident_faces_cover (U : TunnelSpan S Z) (F : LadderFace) (hF : F.uses U.edge) :
    F = U.firstFace ∨ F = U.secondFace := by
  obtain ⟨A, B, h⟩ := segment_face_options U.edge
  rcases h U.firstFace U.first_uses with h₁ | h₁ <;>
    rcases h U.secondFace U.second_uses with h₂ | h₂
  · exact (U.faces_ne (h₁.trans h₂.symm)).elim
  · exact (h F hF).imp (fun e => e.trans h₁.symm) (fun e => e.trans h₂.symm)
  · exact (h F hF).symm.imp (fun e => e.trans h₁.symm) (fun e => e.trans h₂.symm)
  · exact (U.faces_ne (h₁.trans h₂.symm)).elim

/-- The bypass gives a rerouted ladder with a connected exterior set
attached at four vertices that cannot share a face. -/
theorem exists_detached_tunnel_core (U : TunnelSpan S Z) (hZ : Disjoint Z S.carrier.verts) :
    ∃ T : LadderSubdivision G, T.vertex = S.vertex ∧
      (∀ f ≠ U.edge, segmentVerts T f = segmentVerts S f) ∧
      segmentVerts T U.edge = {x | x ∈ U.reroute.replacement.support} ∧
      T.carrier.verts ⊆ S.carrier.verts ∪ walkInterior U.reroute.bypass ∧
      U.detached ⊆ (T.carrier.verts ∪ Z)ᶜ ∧
      U.feet ⊆ T.carrier.verts ∧
      ∀ F : LadderFace, ¬ U.feet ⊆ F.boundary T := by
  obtain ⟨T, hv, ho, hn, hs, hret⟩ := U.reroute.exists_rerouted_ladder
  have hoff (x : V) (hx : x ∈ walkInterior U.reroute.middle) :
      x ∉ T.carrier.verts ∪ Z :=
    fun h => h.elim (hret hx) (fun h => Set.disjoint_left.mp hZ h (segment_subset S U.edge (U.middle_on hx.1)))
  have h₂ : U.y₂ ∈ U.firstFace.boundary T :=
    (U.boundary_off_segment_iff T ho hn (U.firstFace.boundary_subset S U.y₂_first)
      U.y₂_off_segment U.firstFace).mpr U.y₂_first
  have h₄ : U.y₄ ∈ U.secondFace.boundary T :=
    (U.boundary_off_segment_iff T ho hn (U.secondFace.boundary_subset S U.y₄_second)
      U.y₄_off_segment U.secondFace).mpr U.y₄_second
  have hx₁ : U.left ∈ segmentVerts T U.edge := by
    rw [hn]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inl
      ((Walk.mem_support_append_iff _ _).mpr (Or.inl U.reroute.before.end_mem_support)))
  have hx₄ : U.right ∈ segmentVerts T U.edge := by
    rw [hn]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inr U.reroute.after.start_mem_support)
  refine ⟨T, hv, ho, hn, hs, ?_, ?_, ?_⟩
  · intro x hx
    have prefix_off {u v : V} (P : G.Walk u v) (hp : P.IsPath) (hP : ¬ P.Nil)
        (hu : u ∈ walkInterior U.reroute.middle)
        (hOff : walkInterior P ⊆ (S.carrier.verts ∪ Z)ᶜ)
        (hd : Disjoint (walkInterior P) (walkInterior U.reroute.bypass))
        (hx : x ∈ P.dropLast.support) : x ∉ T.carrier.verts ∪ Z := by
      have hf := (Set.ext_iff.mp (walkPrefix_eq P hp hP) x).mp hx
      rcases hf with h | h
      · exact hoff x (h.symm ▸ hu)
      · rintro (ha | ha)
        · exact (hs ha).elim (fun he => hOff h (Or.inl he)) (Set.disjoint_left.mp hd h)
        · exact hOff h (Or.inr ha)
    rcases hx with (h | h) | h
    · exact hoff x h
    · exact prefix_off U.P₂ U.P₂_path U.P₂_nontrivial U.x₂_retired U.P₂_off U.P₂_avoids_bypass h
    · exact prefix_off U.P₄ U.P₄_path U.P₄_nontrivial U.x₄_retired U.P₄_off U.P₄_avoids_bypass h
  · intro x hx
    change x = U.left ∨ x = U.right ∨ x = U.y₂ ∨ x = U.y₄ at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact segment_subset T U.edge hx₁
    · exact segment_subset T U.edge hx₄
    · exact U.firstFace.boundary_subset T h₂
    · exact U.secondFace.boundary_subset T h₄
  · intro F hF
    have hh := face_uses_of_two_segment_vertices T U.edge F U.reroute.distinct hx₁ hx₄
      (hF (Or.inl rfl)) (hF (Or.inr (Or.inl rfl)))
    rcases U.incident_faces_cover F hh with rfl | rfl
    · exact U.y₄_not_first ((U.boundary_off_segment_iff T ho hn
        (U.secondFace.boundary_subset S U.y₄_second) U.y₄_off_segment U.firstFace).mp
        (hF (Or.inr (Or.inr (Or.inr rfl)))))
    · exact U.y₂_not_second ((U.boundary_off_segment_iff T ho hn
        (U.firstFace.boundary_subset S U.y₂_first) U.y₂_off_segment U.secondFace).mp
        (hF (Or.inr (Or.inr (Or.inl rfl)))))

end TunnelSpan

end Paper2.ExtNT2016
