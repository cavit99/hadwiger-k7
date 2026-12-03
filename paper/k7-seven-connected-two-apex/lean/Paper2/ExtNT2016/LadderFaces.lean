module

public import Paper2.ExtNT2016.RungBags

/-! The rim faces and quadrilateral faces of the circular ladder.
Incidence is carried through a subdivision by the replacement paths. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

inductive LadderFace where
  | rim (side : Fin 2)
  | cell (i : Fin 104)
  deriving DecidableEq

def LadderFace.uses : LadderFace → LadderEdge → Prop
  | .rim s, .rim t _ => s = t
  | .rim _, .rung _ => False
  | .cell i, .rim _ j => i = j
  | .cell i, .rung j => j = i ∨ j = i + 1

variable {V : Type} {G : SimpleGraph V}

def LadderFace.boundary (F : LadderFace) (S : LadderSubdivision G) : Set V :=
  {x | ∃ e, F.uses e ∧ x ∈ (S.path e).support}

theorem LadderFace.boundary_subset (F : LadderFace) (S : LadderSubdivision G) :
    F.boundary S ⊆ S.carrier.verts :=
  fun _ ⟨e, _, hx⟩ => segment_subset S e hx

theorem carrier_has_face (S : LadderSubdivision G) {x : V} (hx : x ∈ S.carrier.verts) :
    ∃ F : LadderFace, x ∈ F.boundary S := by
  rw [LadderSubdivision.carrier, Subgraph.verts_iSup] at hx
  obtain ⟨e, he⟩ := mem_iUnion.mp hx
  have hs := (S.path e).mem_verts_toSubgraph.mp he
  cases e with
  | rim s i => exact ⟨.rim s, .rim s i, rfl, hs⟩
  | rung i => exact ⟨.cell i, .rung i, Or.inl rfl, hs⟩

private theorem branch_on_edge (S : LadderSubdivision G) (v : LadderVertex) (e : LadderEdge) :
    S.vertex v ∈ (S.path e).support ↔ v = e.start ∨ v = e.finish := by
  constructor
  · intro hx
    by_contra! h
    refine S.avoidsBranches e _ hx ?_ ?_ (mem_range_self v)
    · exact S.vertex.injective.ne h.1
    · exact S.vertex.injective.ne h.2
  · rintro (rfl | rfl)
    · exact (S.path e).start_mem_support
    · exact (S.path e).end_mem_support

private theorem rung_contains_branch (S : LadderSubdivision G) (s : Fin 2) (i : Fin 104) :
    S.vertex (s, i) ∈ (S.path (.rung i)).support := by
  rw [branch_on_edge]
  fin_cases s
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem rim_face_at_branch (S : LadderSubdivision G) (s t : Fin 2) (i : Fin 104) :
    S.vertex (s, i) ∈ (LadderFace.rim t).boundary S ↔ t = s := by
  constructor
  · rintro ⟨e, he, hx⟩
    cases e with
    | rung j => exact he.elim
    | rim r j =>
      have h : s = r := ((branch_on_edge S (s, i) (.rim r j)).mp hx).elim
        (congrArg Prod.fst) (congrArg Prod.fst)
      exact he.trans h.symm
  · rintro rfl
    exact ⟨.rim t i, rfl, (S.path (.rim t i)).start_mem_support⟩

theorem cell_face_at_branch (S : LadderSubdivision G) (s : Fin 2) (i j : Fin 104) :
    S.vertex (s, j) ∈ (LadderFace.cell i).boundary S ↔ j = i ∨ j = i + 1 := by
  constructor
  · rintro ⟨e, he, hx⟩
    cases e with
    | rim r k =>
      change i = k at he
      subst k
      exact ((branch_on_edge S (s, j) (.rim r i)).mp hx).imp
        (congrArg Prod.snd) (congrArg Prod.snd)
    | rung k =>
      have h : j = k := ((branch_on_edge S (s, j) (.rung k)).mp hx).elim
        (congrArg Prod.snd) (congrArg Prod.snd)
      exact h.symm ▸ he
  · intro h
    exact ⟨.rung j, h, rung_contains_branch S s j⟩

theorem face_at_interior (S : LadderSubdivision G) {e : LadderEdge} {x : V}
    (hx : x ∈ S.interior e) (F : LadderFace) : x ∈ F.boundary S ↔ F.uses e := by
  constructor
  · rintro ⟨f, hf, hs⟩
    have h0 := S.avoidsBranches e x hx.1 hx.2.1 hx.2.2
    have hs0 : x ≠ S.vertex f.start := fun h => h0 ⟨f.start, h.symm⟩
    have hs1 : x ≠ S.vertex f.finish := fun h => h0 ⟨f.finish, h.symm⟩
    have hef : e = f := Classical.byContradiction
      (fun h => S.privateInteriors h x hx.1 hx.2.1 hx.2.2 hs hs0 hs1)
    exact hef.symm ▸ hf
  · exact fun h => ⟨e, h, hx.1⟩

theorem carrier_vertex_or_interior (S : LadderSubdivision G) {x : V}
    (hx : x ∈ S.carrier.verts) :
    x ∈ range S.vertex ∨ ∃ e, x ∈ S.interior e := by
  by_cases h : x ∈ range S.vertex
  · exact Or.inl h
  · rw [LadderSubdivision.carrier, Subgraph.verts_iSup] at hx
    obtain ⟨e, he⟩ := mem_iUnion.mp hx
    exact Or.inr ⟨e, (S.path e).mem_verts_toSubgraph.mp he,
      fun he => h ⟨e.start, he.symm⟩, fun he => h ⟨e.finish, he.symm⟩⟩

theorem common_rim_eq (S : LadderSubdivision G) {s t : Fin 2} {x : V}
    (hs : x ∈ (LadderFace.rim s).boundary S) (ht : x ∈ (LadderFace.rim t).boundary S) :
    s = t := by
  rcases carrier_vertex_or_interior S ((LadderFace.rim s).boundary_subset S hs) with
    ⟨⟨r, i⟩, rfl⟩ | ⟨e, he⟩
  · exact ((rim_face_at_branch S r s i).mp hs).trans ((rim_face_at_branch S r t i).mp ht).symm
  · cases e with
    | rim r i => exact ((face_at_interior S he _).mp hs).trans ((face_at_interior S he _).mp ht).symm
    | rung i => exact ((face_at_interior S he _).mp hs).elim

theorem common_cell_consecutive (S : LadderSubdivision G) {i j : Fin 104}
    (hne : i ≠ j) {x : V} (hi : x ∈ (LadderFace.cell i).boundary S)
    (hj : x ∈ (LadderFace.cell j).boundary S) : i + 1 = j ∨ j + 1 = i := by
  have h (k : Fin 104) (hi : k = i ∨ k = i + 1) (hj : k = j ∨ k = j + 1) :
      i + 1 = j ∨ j + 1 = i := by
    rcases hi with rfl | hk <;> rcases hj with hk' | hk'
    · exact (hne hk').elim
    · exact Or.inr hk'.symm
    · exact Or.inl (hk.symm.trans hk')
    · exact (hne (add_right_cancel (hk.symm.trans hk'))).elim
  rcases carrier_vertex_or_interior S ((LadderFace.cell i).boundary_subset S hi) with
    ⟨⟨s, k⟩, rfl⟩ | ⟨e, he⟩
  · exact h k ((cell_face_at_branch S s i k).mp hi) ((cell_face_at_branch S s j k).mp hj)
  · cases e with
    | rim s k => exact (hne (((face_at_interior S he _).mp hi).trans
        ((face_at_interior S he _).mp hj).symm)).elim
    | rung k => exact h k ((face_at_interior S he _).mp hi) ((face_at_interior S he _).mp hj)

private theorem no_cell_triangle {i j k : Fin 104}
    (hij : i + 1 = j ∨ j + 1 = i) (hjk : j + 1 = k ∨ k + 1 = j)
    (hik : i + 1 = k ∨ k + 1 = i) : False := by
  rcases hij with hij | hij <;> rcases hjk with hjk | hjk <;> rcases hik with hik | hik
  all_goals
    apply_fun Fin.val at hij hjk hik
    simp only [Fin.val_add, Fin.val_one] at hij hjk hik
    have := i.isLt
    have := j.isLt
    have := k.isLt
    omega

/-- The dual of the circular ladder has no four-clique. Here a dual
adjacency means that the two boundaries share a vertex. -/
theorem no_four_coincident_faces (S : LadderSubdivision G) (F : Fin 4 → LadderFace)
    (hF : Function.Injective F) (hi : ∀ a b, a ≠ b → ((F a).boundary S ∩ (F b).boundary S).Nonempty) :
    False := by
  have no_three (a b c : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (i j k : Fin 104) (ha : F a = .cell i) (hb : F b = .cell j) (hc : F c = .cell k) : False := by
    obtain ⟨x, hx, hy⟩ := hi a b hab
    obtain ⟨y, hy', hz⟩ := hi b c hbc
    obtain ⟨z, hz', hx'⟩ := hi a c hac
    rw [ha] at hx hz'
    rw [hb] at hy hy'
    rw [hc] at hz hx'
    have ne {a b : Fin 4} {i j : Fin 104} (h : a ≠ b) (ha : F a = .cell i)
        (hb : F b = .cell j) : i ≠ j :=
      fun he => h (hF (ha.trans (he ▸ hb.symm)))
    exact no_cell_triangle (common_cell_consecutive S (ne hab ha hb) hx hy)
      (common_cell_consecutive S (ne hbc hb hc) hy' hz)
      (common_cell_consecutive S (ne hac ha hc) hz' hx')
  by_cases h : ∃ a s, F a = .rim s
  · obtain ⟨a, s, ha⟩ := h
    have only_cells (b : Fin 3) : ∃ j, F (a.succAbove b) = .cell j := by
      have hne := Fin.succAbove_ne a b
      cases hb : F (a.succAbove b) with
      | cell j => exact ⟨j, rfl⟩
      | rim t =>
        obtain ⟨x, hx, hy⟩ := hi (a.succAbove b) a hne
        rw [hb] at hx
        rw [ha] at hy
        have hst := common_rim_eq S hx hy
        exact (hne (hF (hb.trans (hst ▸ ha.symm)))).elim
    obtain ⟨i, h0⟩ := only_cells 0
    obtain ⟨j, h1⟩ := only_cells 1
    obtain ⟨k, h2⟩ := only_cells 2
    exact no_three _ _ _ (Fin.succAbove_right_injective.ne (by decide : (0 : Fin 3) ≠ 1))
      (Fin.succAbove_right_injective.ne (by decide : (1 : Fin 3) ≠ 2))
      (Fin.succAbove_right_injective.ne (by decide : (0 : Fin 3) ≠ 2)) i j k h0 h1 h2
  · have only_cells (a : Fin 4) : ∃ j, F a = .cell j := by
      cases ha : F a with
      | cell i => exact ⟨i, rfl⟩
      | rim s => exact (h ⟨a, s, ha⟩).elim
    obtain ⟨i, h0⟩ := only_cells 0
    obtain ⟨j, h1⟩ := only_cells 1
    obtain ⟨k, h2⟩ := only_cells 2
    exact no_three 0 1 2 (by decide) (by decide) (by decide) i j k h0 h1 h2

def Cofacial (S : LadderSubdivision G) (x y : V) : Prop :=
  ∃ F : LadderFace, x ∈ F.boundary S ∧ y ∈ F.boundary S

/-- The specialised attachment lemma of Norin–Thomas (4.1) up to the
location of the three feet. Pairwise cofacial attachments either lie on
one face or contain a triple with no common face. -/
theorem face_or_attachment_triple [Finite V] (S : LadderSubdivision G) (A : Set V)
    (hA : A ⊆ S.carrier.verts) (hpair : ∀ x ∈ A, ∀ y ∈ A, Cofacial S x y) :
    (∃ F : LadderFace, A ⊆ F.boundary S) ∨
      ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, ∀ F : LadderFace,
        ¬ (x ∈ F.boundary S ∧ y ∈ F.boundary S ∧ z ∈ F.boundary S) := by
  classical
  by_cases hcommon : ∃ F : LadderFace, A ⊆ F.boundary S
  · exact Or.inl hcommon
  · right
    let : Fintype V := Fintype.ofFinite V
    let P (n : ℕ) := ∃ B : Finset V, (B : Set V) ⊆ A ∧ B.card = n ∧
      ∀ F : LadderFace, ∃ x ∈ B, x ∉ F.boundary S
    have hex : ∃ n, P n := by
      refine ⟨A.toFinset.card, A.toFinset, by simp, rfl, ?_⟩
      intro F
      by_contra! h
      exact hcommon ⟨F, fun x hx => h x (by simpa using hx)⟩
    obtain ⟨B, hBA, hcard, hbad⟩ := Nat.find_spec hex
    have has_face (x : ↥B) : ∃ F : LadderFace,
        x.val ∉ F.boundary S ∧ ∀ y ∈ B, y ≠ x.val → y ∈ F.boundary S := by
      have hcover : ∃ F : LadderFace, ∀ y ∈ B.erase x.val, y ∈ F.boundary S := by
        by_contra! hn
        have hP : P (B.erase x.val).card := ⟨B.erase x.val,
          fun _ hy => hBA (Finset.mem_of_mem_erase hy), rfl, hn⟩
        have hmin := Nat.find_min' hex hP
        rw [← hcard, Finset.card_erase_of_mem x.property] at hmin
        have hpos := Finset.card_pos.mpr ⟨x.val, x.property⟩
        omega
      obtain ⟨F, hF⟩ := hcover
      refine ⟨F, ?_, fun y hy hn => hF y (Finset.mem_erase.mpr ⟨hn, hy⟩)⟩
      intro hx
      obtain ⟨y, hy, hy'⟩ := hbad F
      by_cases he : y = x.val
      · exact hy' (he.symm ▸ hx)
      · exact hy' (hF y (Finset.mem_erase.mpr ⟨he, hy⟩))
    have hsmall : B.card ≤ 3 := by
      by_contra! hl
      have h4 : 4 ≤ Fintype.card ↥B := by simpa using (Nat.succ_le_of_lt hl)
      let lift (a : Fin 4) : ↥B := (Fintype.equivFin ↥B).symm (Fin.castLE h4 a)
      have hli : Function.Injective lift :=
        (Fintype.equivFin ↥B).symm.injective.comp (Fin.castLE_injective h4)
      choose F hF using fun a : Fin 4 => has_face (lift a)
      have hf_ne {a b : Fin 4} (hn : a ≠ b) : (lift a).val ≠ (lift b).val :=
        fun he => hn (hli (Subtype.ext he))
      apply no_four_coincident_faces S F
      · intro a b he
        by_contra hn
        apply (hF a).1
        rw [he]
        exact (hF b).2 _ (lift a).property (hf_ne hn)
      · intro a b hne
        have other : ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by
          by_contra! hn
          have hsubset : (Finset.univ : Finset (Fin 4)) ⊆ {a, b} := by
            intro z _
            by_cases hz : z = a
            · simp [hz]
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hn z hz))
          have hh := Finset.card_le_card hsubset
          simp [hne] at hh
        obtain ⟨d, hda, hdb⟩ := other
        exact ⟨(lift d).val, (hF a).2 _ (lift d).property (hf_ne hda),
          (hF b).2 _ (lift d).property (hf_ne hdb)⟩
    obtain ⟨x, hx, _⟩ := hbad (.rim 0)
    obtain ⟨F₁, hF₁⟩ := carrier_has_face S (hA (hBA hx))
    obtain ⟨y, hy, hy'⟩ := hbad F₁
    have hyx : y ≠ x := fun h => hy' (h.symm ▸ hF₁)
    obtain ⟨F₂, hFx, hFy⟩ := hpair x (hBA hx) y (hBA hy)
    obtain ⟨z, hz, hz'⟩ := hbad F₂
    have hzx : z ≠ x := fun h => hz' (h.symm ▸ hFx)
    have hzy : z ≠ y := fun h => hz' (h.symm ▸ hFy)
    have hsub : ({x, y, z} : Finset V) ⊆ B := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hB : ({x, y, z} : Finset V) = B := Finset.eq_of_subset_of_card_le hsub
      (by simpa [Ne.symm hyx, Ne.symm hzx, Ne.symm hzy] using hsmall)
    refine ⟨x, hBA hx, y, hBA hy, z, hBA hz, fun F h => ?_⟩
    obtain ⟨w, hw, hw'⟩ := hbad F
    rw [← hB] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    exact hw' (hw.elim (fun he => he.symm ▸ h.1) (fun he =>
      he.elim (fun he => he.symm ▸ h.2.1) (fun he => he.symm ▸ h.2.2)))

theorem rim_cell_inter (S : LadderSubdivision G) (s : Fin 2) (i : Fin 104) :
    (LadderFace.rim s).boundary S ∩ (LadderFace.cell i).boundary S =
      {x | x ∈ (S.path (.rim s i)).support} := by
  ext x
  constructor
  · rintro ⟨hr, hc⟩
    rcases carrier_vertex_or_interior S ((LadderFace.rim s).boundary_subset S hr) with
      ⟨⟨t, j⟩, rfl⟩ | ⟨e, he⟩
    · have hs := (rim_face_at_branch S t s j).mp hr
      subst t
      change S.vertex (s, j) ∈ (S.path (.rim s i)).support
      rw [branch_on_edge]
      exact ((cell_face_at_branch S s i j).mp hc).imp
        (congrArg (Prod.mk s)) (congrArg (Prod.mk s))
    · cases e with
      | rung j => exact ((face_at_interior S he _).mp hr).elim
      | rim t j =>
        have hs : s = t := (face_at_interior S he _).mp hr
        have hi : i = j := (face_at_interior S he _).mp hc
        subst t j
        exact he.1
  · exact fun hx => ⟨⟨.rim s i, rfl, hx⟩, ⟨.rim s i, rfl, hx⟩⟩

private theorem shared_consecutive_column (i j : Fin 104)
    (h₀ : j = i ∨ j = i + 1) (h₁ : j = i + 1 ∨ j = i + 1 + 1) : j = i + 1 := by
  rcases h₀ with hi | hi
  · rcases h₁ with hj | hj
    · exact hj
    · have hh := congrArg Fin.val (hi.symm.trans hj)
      simp only [Fin.val_add, Fin.val_one] at hh
      have := i.isLt
      omega
  · exact hi

theorem consecutive_cell_inter (S : LadderSubdivision G) (i : Fin 104) :
    (LadderFace.cell i).boundary S ∩ (LadderFace.cell (i + 1)).boundary S =
      {x | x ∈ (S.path (.rung (i + 1))).support} := by
  ext x
  constructor
  · rintro ⟨h₀, h₁⟩
    rcases carrier_vertex_or_interior S ((LadderFace.cell i).boundary_subset S h₀) with
      ⟨⟨s, j⟩, rfl⟩ | ⟨e, he⟩
    · have hj := shared_consecutive_column i j ((cell_face_at_branch S s i j).mp h₀)
        ((cell_face_at_branch S s (i + 1) j).mp h₁)
      subst j
      exact rung_contains_branch S s (i + 1)
    · cases e with
      | rim t j =>
        have h : i = i + 1 := ((face_at_interior S he _).mp h₀).trans
          ((face_at_interior S he _).mp h₁).symm
        exact (LadderEdge.ends_ne (.rim t i) (congrArg (Prod.mk t) h)).elim
      | rung j =>
        have hj := shared_consecutive_column i j ((face_at_interior S he _).mp h₀)
          ((face_at_interior S he _).mp h₁)
        subst j
        exact he.1
  · exact fun hx => ⟨⟨.rung (i + 1), Or.inr rfl, hx⟩, ⟨.rung (i + 1), Or.inl rfl, hx⟩⟩

/-- The feet of an attachment triad lie on the three segments at one
branch vertex, and no face contains all three. -/
def LocalTriadFeet (S : LadderSubdivision G) (A : Set V) : Prop :=
  ∃ (s : Fin 2) (i : Fin 104) (x y z : V),
    x ∈ A ∧ y ∈ A ∧ z ∈ A ∧
    x ∈ (S.path (.rim s i)).support ∧
    y ∈ (S.path (.rim s (i + 1))).support ∧
    z ∈ (S.path (.rung (i + 1))).support ∧
    ∀ F : LadderFace, ¬ (x ∈ F.boundary S ∧ y ∈ F.boundary S ∧ z ∈ F.boundary S)

private theorem triad_of_rim_two_cells (S : LadderSubdivision G) (A : Set V)
    {s : Fin 2} {i j : Fin 104} {x y z : V}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hrx : x ∈ (LadderFace.rim s).boundary S) (hry : y ∈ (LadderFace.rim s).boundary S)
    (hix : x ∈ (LadderFace.cell i).boundary S) (hiz : z ∈ (LadderFace.cell i).boundary S)
    (hjy : y ∈ (LadderFace.cell j).boundary S) (hjz : z ∈ (LadderFace.cell j).boundary S)
    (hn : ∀ F : LadderFace, ¬ (x ∈ F.boundary S ∧ y ∈ F.boundary S ∧ z ∈ F.boundary S)) :
    LocalTriadFeet S A := by
  have hne : i ≠ j := by
    rintro rfl
    exact hn (.cell i) ⟨hix, hjy, hiz⟩
  rcases common_cell_consecutive S hne hiz hjz with he | he
  · subst j
    refine ⟨s, i, x, y, z, hx, hy, hz, ?_, ?_, ?_, hn⟩
    · change x ∈ {a | a ∈ (S.path (.rim s i)).support}
      rw [← rim_cell_inter]
      exact ⟨hrx, hix⟩
    · change y ∈ {a | a ∈ (S.path (.rim s (i + 1))).support}
      rw [← rim_cell_inter]
      exact ⟨hry, hjy⟩
    · change z ∈ {a | a ∈ (S.path (.rung (i + 1))).support}
      rw [← consecutive_cell_inter]
      exact ⟨hiz, hjz⟩
  · subst i
    refine ⟨s, j, y, x, z, hy, hx, hz, ?_, ?_, ?_, fun F h => hn F ⟨h.2.1, h.1, h.2.2⟩⟩
    · change y ∈ {a | a ∈ (S.path (.rim s j)).support}
      rw [← rim_cell_inter]
      exact ⟨hry, hjy⟩
    · change x ∈ {a | a ∈ (S.path (.rim s (j + 1))).support}
      rw [← rim_cell_inter]
      exact ⟨hrx, hix⟩
    · change z ∈ {a | a ∈ (S.path (.rung (j + 1))).support}
      rw [← consecutive_cell_inter]
      exact ⟨hjz, hiz⟩

private theorem localise_attachment_triple (S : LadderSubdivision G) (A : Set V)
    (hpair : ∀ x ∈ A, ∀ y ∈ A, Cofacial S x y) {x y z : V}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hn : ∀ F : LadderFace, ¬ (x ∈ F.boundary S ∧ y ∈ F.boundary S ∧ z ∈ F.boundary S)) :
    LocalTriadFeet S A := by
  obtain ⟨F, hxF, hyF⟩ := hpair x hx y hy
  obtain ⟨J, hyJ, hzJ⟩ := hpair y hy z hz
  obtain ⟨K, hzK, hxK⟩ := hpair z hz x hx
  have hFJ : F ≠ J := fun he => hn F ⟨hxF, hyF, he.symm ▸ hzJ⟩
  have hJK : J ≠ K := fun he => hn J ⟨he.symm ▸ hxK, hyJ, hzJ⟩
  have hKF : K ≠ F := fun he => hn K ⟨hxK, he.symm ▸ hyF, hzK⟩
  cases F with
  | rim s =>
    cases J with
    | rim t => exact (hFJ (congrArg LadderFace.rim (common_rim_eq S hyF hyJ))).elim
    | cell j =>
      cases K with
      | rim t => exact (hKF (congrArg LadderFace.rim (common_rim_eq S hxK hxF))).elim
      | cell k => exact triad_of_rim_two_cells S A hx hy hz hxF hyF hxK hzK hyJ hzJ hn
  | cell i =>
    cases J with
    | rim s =>
      cases K with
      | rim t => exact (hJK (congrArg LadderFace.rim (common_rim_eq S hzJ hzK))).elim
      | cell k =>
        exact triad_of_rim_two_cells S A hy hz hx hyJ hzJ hyF hxF hzK hxK
          (fun F h => hn F ⟨h.2.2, h.1, h.2.1⟩)
    | cell j =>
      cases K with
      | rim s =>
        exact triad_of_rim_two_cells S A hz hx hy hzK hxK hzJ hyJ hxF hyF
          (fun F h => hn F ⟨h.2.1, h.2.2, h.1⟩)
      | cell k =>
        have ne {a b : Fin 104} (h : LadderFace.cell a ≠ LadderFace.cell b) : a ≠ b :=
          fun he => h (congrArg LadderFace.cell he)
        exact (no_cell_triangle (common_cell_consecutive S (ne hFJ) hyF hyJ)
          (common_cell_consecutive S (ne hJK) hzJ hzK)
          (common_cell_consecutive S (ne hKF.symm) hxF hxK)).elim

/-- A pairwise-cofacial attachment set is contained in a single face
or contains a local attachment triad. -/
theorem face_or_local_triad [Finite V] (S : LadderSubdivision G) (A : Set V)
    (hA : A ⊆ S.carrier.verts) (hpair : ∀ x ∈ A, ∀ y ∈ A, Cofacial S x y) :
    (∃ F : LadderFace, A ⊆ F.boundary S) ∨ LocalTriadFeet S A := by
  rcases face_or_attachment_triple S A hA hpair with h | ⟨x, hx, y, hy, z, hz, hn⟩
  · exact Or.inl h
  · exact Or.inr (localise_attachment_triple S A hpair hx hy hz hn)

end Paper2.ExtNT2016
