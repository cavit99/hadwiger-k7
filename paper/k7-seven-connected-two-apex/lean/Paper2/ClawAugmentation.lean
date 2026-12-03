module

public import Paper2.IsolatedClawPage

/-! The dummy path between the ordered spine marks of a claw page. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {m : ℕ}

namespace ClawAugmentation

variable (G) (f : Fin m ↪ V)

/-- Keep the real edges and add exactly the dummy chain and its two
spokes per mark. The boundary carrier specifies which real vertices to retain. -/
def graph : SimpleGraph (V ⊕ Fin (m + 1)) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inr i, .inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | .inl x, .inr j => ∃ i : Fin m, f i = x ∧ (j = i.castSucc ∨ j = i.succ)
    | .inr j, .inl x => ∃ i : Fin m, f i = x ∧ (j = i.castSucc ∨ j = i.succ)
  symm := by
    refine ⟨?_⟩
    rintro (x | i) (y | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  loopless := by
    refine ⟨?_⟩
    rintro (x | i) h
    · exact G.irrefl h
    · change i.val + 1 = i.val ∨ i.val + 1 = i.val at h
      omega

def realHom : G →g graph G f :=
  ⟨Sum.inl, fun h => h⟩

def realEmbedding : G ↪g graph G f where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

theorem real_walk_vertices {u v : V} (p : G.Walk u v) :
    walkVertices (p.map (realHom G f)) = Sum.inl '' walkVertices p := by
  ext x
  change x ∈ (p.map (realHom G f)).support ↔ _
  rw [Walk.support_map, List.mem_map]
  rfl

/-- A path avoiding the dummy chain projects to the unaugmented graph
with the same real vertices. -/
theorem real_path {u v : V} (p : (graph G f).Walk (.inl u) (.inl v)) (hp : p.IsPath)
    (h : walkVertices p ⊆ range Sum.inl) :
    ∃ w : G.Walk u v, w.IsPath ∧ walkVertices p = Sum.inl '' walkVertices w := by
  let E := (realEmbedding G f).isoInduceRange
  let h' (x : V ⊕ Fin (m + 1)) (hx : x ∈ p.support) := h hx
  let P := p.induce (range Sum.inl) h'
  let W := P.map E.symm.toHom
  have he (x : V) (hx : Sum.inl x ∈ range (Sum.inl : V → V ⊕ Fin (m + 1))) :
      E.symm ⟨Sum.inl x, hx⟩ = x :=
    E.symm_apply_apply x
  let w := W.copy (he u _) (he v _)
  have hP : P.IsPath := Walk.IsPath.of_map (f := (Embedding.induce (range Sum.inl)).toHom)
    ((Walk.map_induce _ h').symm ▸ hp)
  have hW : W.IsPath := (Walk.isPath_map_iff_of_injective (f := E.symm.toHom) E.symm.injective).mpr hP
  have hcopy : w.support = W.support := Walk.support_copy W (he u _) (he v _)
  refine ⟨w, ?_, ?_⟩
  · rw [Walk.isPath_def, hcopy]
    exact hW.support_nodup
  · ext z
    change z ∈ p.support ↔ z ∈ Sum.inl '' {x | x ∈ w.support}
    have supp : w.support = P.support.map (fun x : range (Sum.inl : V → V ⊕ Fin (m + 1)) =>
        E.symm x) := hcopy.trans (Walk.support_map E.symm.toHom P)
    rw [supp]
    have hz (x : range (Sum.inl : V → V ⊕ Fin (m + 1))) : Sum.inl (E.symm x) = x.val :=
      congrArg Subtype.val (E.apply_symm_apply x)
    constructor
    · intro hz'
      let x : range (Sum.inl : V → V ⊕ Fin (m + 1)) := ⟨z, h hz'⟩
      have hx : x ∈ P.support := by
        change x ∈ (p.induce (range Sum.inl) h').support
        rw [Walk.support_induce, List.mem_attachWith]
        exact hz'
      exact ⟨E.symm x, List.mem_map.mpr ⟨x, hx, rfl⟩, hz x⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      change x ∈ (p.induce (range Sum.inl) h').support at hx
      rw [Walk.support_induce, List.mem_attachWith] at hx
      exact (hz x).symm ▸ hx

theorem dummy_succ (k : ℕ) (hk : k + 1 ≤ m) :
    (graph G f).Adj (.inr ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)
      (.inr ⟨k + 1, Nat.lt_succ_of_le hk⟩) := Or.inl rfl

/-- The initial part of the dummy path, including dummy vertex (k). -/
def dummyWalk (k : ℕ) (hk : k ≤ m) :
    (graph G f).Walk (.inr 0) (.inr ⟨k, Nat.lt_succ_of_le hk⟩) :=
  match k with
  | 0 => .nil
  | k + 1 => (dummyWalk k (Nat.le_of_succ_le hk)).concat (dummy_succ G f k hk)

theorem mem_dummyWalk {k : ℕ} (hk : k ≤ m) {x : V ⊕ Fin (m + 1)} :
    x ∈ walkVertices (dummyWalk G f k hk) ↔ ∃ j : Fin (m + 1), x = .inr j ∧ j.val ≤ k := by
  induction k with
  | zero =>
    change x ∈ [Sum.inr 0] ↔ _
    simp only [List.mem_singleton, Nat.le_zero]
    exact ⟨fun h => ⟨0, h, rfl⟩, fun ⟨j, h, hj⟩ => h.trans (congrArg Sum.inr (Fin.ext hj))⟩
  | succ k ih =>
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    let s : Fin (m + 1) := ⟨k + 1, Nat.lt_succ_of_le hk⟩
    change x ∈ ((dummyWalk G f k hk').concat
      (show (graph G f).Adj (.inr ⟨k, Nat.lt_succ_of_le hk'⟩) (.inr s) from Or.inl rfl)).support ↔ _
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    change x ∈ walkVertices (dummyWalk G f k hk') ∨ x = .inr s ↔ _
    rw [ih hk']
    refine ⟨?_, ?_⟩
    · rintro (⟨j, hj, hj'⟩ | rfl)
      · exact ⟨j, hj, Nat.le.step hj'⟩
      · exact ⟨s, rfl, le_rfl⟩
    · rintro ⟨j, rfl, hj⟩
      rcases Nat.lt_or_eq_of_le hj with hl | he
      · exact Or.inl ⟨j, rfl, Nat.le_of_lt_succ hl⟩
      · exact Or.inr (congrArg Sum.inr (Fin.ext he))

theorem dummyWalk_isPath (k : ℕ) (hk : k ≤ m) : (dummyWalk G f k hk).IsPath := by
  induction k with
  | zero => simp [dummyWalk]
  | succ k ih =>
    change ((dummyWalk G f k (Nat.le_of_succ_le hk)).concat
      (show (graph G f).Adj (.inr ⟨k, by omega⟩) (.inr ⟨k + 1, by omega⟩) from Or.inl rfl)).IsPath
    apply (ih _).concat
    intro h
    obtain ⟨j, hj, hle⟩ := (mem_dummyWalk G f _).mp h
    have he := congrArg Fin.val (Sum.inr_injective hj)
    change k + 1 = j.val at he
    omega

theorem dummyWalk_vertices :
    walkVertices (dummyWalk G f m le_rfl) = range Sum.inr := by
  ext x
  rw [mem_dummyWalk]
  exact ⟨fun ⟨j, hj, _⟩ => ⟨j, hj.symm⟩, fun ⟨j, hj⟩ => ⟨j, hj.symm, Nat.le_of_lt_succ j.isLt⟩⟩

theorem dummyWalk_length (k : ℕ) (hk : k ≤ m) : (dummyWalk G f k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [dummyWalk, Walk.length_concat, ih]

theorem dummyWalk_getVert (k : ℕ) (hk : k ≤ m) (r : ℕ) (hr : r ≤ k) :
    (dummyWalk G f k hk).getVert r = .inr ⟨r, Nat.lt_succ_of_le (hr.trans hk)⟩ := by
  induction k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hr; rfl
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hr with h | rfl
    · have hle : r ≤ k := Nat.le_of_lt_succ h
      rw [dummyWalk, Walk.concat_eq_append, Walk.getVert_append', dummyWalk_length]
      simpa only [hle, ite_true] using ih (Nat.le_of_succ_le hk) hle
    · simpa only [dummyWalk_length] using (dummyWalk G f (k + 1) hk).getVert_length

end ClawAugmentation

namespace IsolatedRailClaw

variable {q n : ℕ} {D : RailDecomp G q (n + 1)} {a b : Fin (n + 1)} {hab : a < b}

open ClawAugmentation

variable (C : IsolatedRailClaw D hab) (i : Fin 3) (f : Fin m ↪ V)

def realIndex : Fin 2 → Fin 4 :=
  Fin.cases 0 (fun _ => i.succ)

def realLabel (j : Fin 2) : Fin q :=
  C.label (realIndex i j)

theorem realLabel_injective : Function.Injective (C.realLabel i) := by
  intro j k h
  fin_cases j <;> fin_cases k
  · rfl
  · exact (Fin.succ_ne_zero i (C.label.injective h.symm)).elim
  · exact (Fin.succ_ne_zero i (C.label.injective h)).elim
  · rfl

theorem realLabel_advances (j : Fin 2) :
    D.contact a (C.realLabel i j) ≠ D.contact b (C.realLabel i j) := by
  fin_cases j
  · exact C.advancing 0
  · exact C.advancing i.succ

theorem realLabel_within (j : Fin 2) :
    walkVertices (D.route hab.le (C.realLabel i j)) ⊆ C.page i := by
  fin_cases j
  · exact C.spine_subset_page i
  · exact C.leaf_subset_page i

/-- The boundary of the augmented real page, in dummy, spine, leaf order. -/
noncomputable def augmentedBoundary (hm : 0 < m) : SectionRailBoundary (graph G f) 3 where
  vertices := Sum.inl '' C.page i ∪ range Sum.inr
  left := Fin.cases (.inr 0) (fun j => .inl (D.contact a (C.realLabel i j)))
  right := Fin.cases (.inr (Fin.last m)) (fun j => .inl (D.contact b (C.realLabel i j)))
  walk := Fin.cases (dummyWalk G f m le_rfl) (fun j => (D.route hab.le (C.realLabel i j)).map (realHom G f))
  path := Fin.cases (dummyWalk_isPath G f m le_rfl)
    (fun j => (Walk.isPath_map_iff_of_injective (f := realHom G f) Sum.inl_injective).mpr (D.route_isPath hab.le (C.realLabel i j)))
  advances := Fin.cases (fun h => Nat.ne_of_lt hm (congrArg Fin.val (Sum.inr_injective h)))
    (fun j h => C.realLabel_advances i j (Sum.inl_injective h))
  disjoint := by
    refine Fin.cases ?_ (fun j => ?_)
    · refine Fin.cases (fun h => (h rfl).elim) (fun k _ => ?_)
      change Disjoint (walkVertices (dummyWalk G f m le_rfl))
        (walkVertices ((D.route hab.le (C.realLabel i k)).map (realHom G f)))
      rw [dummyWalk_vertices, real_walk_vertices]
      exact Set.disjoint_left.mpr (by rintro _ ⟨d, rfl⟩ ⟨v, _, h⟩; cases h)
    · refine Fin.cases (fun _ => ?_) (fun k hne => ?_)
      · change Disjoint (walkVertices ((D.route hab.le (C.realLabel i j)).map (realHom G f)))
          (walkVertices (dummyWalk G f m le_rfl))
        rw [dummyWalk_vertices, real_walk_vertices]
        exact Set.disjoint_left.mpr (by rintro _ ⟨v, _, rfl⟩ ⟨d, h⟩; cases h)
      · change Disjoint (walkVertices ((D.route hab.le (C.realLabel i j)).map (realHom G f)))
          (walkVertices ((D.route hab.le (C.realLabel i k)).map (realHom G f)))
        rw [real_walk_vertices, real_walk_vertices]
        exact Set.disjoint_image_of_injective Sum.inl_injective
          (D.route_disjoint hab.le hab.le (fun h => hne (congrArg Fin.succ (C.realLabel_injective i h))))
  within := by
    refine Fin.cases ?_ (fun j => ?_)
    · change walkVertices (dummyWalk G f m le_rfl) ⊆ Sum.inl '' C.page i ∪ range Sum.inr
      rw [dummyWalk_vertices]
      exact subset_union_right
    · change walkVertices ((D.route hab.le (C.realLabel i j)).map (realHom G f)) ⊆
        Sum.inl '' C.page i ∪ range Sum.inr
      rw [real_walk_vertices]
      exact (Set.image_mono (C.realLabel_within i j)).trans subset_union_left

theorem real_mem_augmentedBoundary (hm : 0 < m) {x : V} :
    Sum.inl x ∈ (C.augmentedBoundary i f hm).vertices ↔ x ∈ C.page i := by
  constructor
  · rintro (⟨y, hy, e⟩ | ⟨j, e⟩)
    · exact Sum.inl_injective e ▸ hy
    · cases e
  · exact fun h => Or.inl ⟨x, h, rfl⟩

theorem augmented_spine (hm : 0 < m) :
    (C.augmentedBoundary i f hm).rail 1 = Sum.inl '' C.spine :=
  real_walk_vertices G f (D.route hab.le (C.label 0))

theorem augmented_leaf (hm : 0 < m) :
    (C.augmentedBoundary i f hm).rail 2 = Sum.inl '' C.leaf i :=
  real_walk_vertices G f (D.route hab.le (C.label i.succ))

/-- Appending the dummy chain to the exact list of real spine exits
produces the augmented page used by Lemma 5.6. -/
noncomputable def augmentedPage (hm : 0 < m) (hmarks : range f = C.marks i) : MarkedClawPage G m where
  graph := graph G f
  boundary := C.augmentedBoundary i f hm
  marks := f
  dummy_rail := dummyWalk_vertices G f
  dummy_left := rfl
  dummy_right := rfl
  mark_on_spine := by
    intro j
    rw [C.augmented_spine i f hm]
    have h : f j ∈ C.marks i := hmarks ▸ mem_range_self j
    exact ⟨f j, h.1, rfl⟩
  mark_before := fun j => ⟨j, rfl, Or.inl rfl⟩
  mark_after := fun j => ⟨j, rfl, Or.inr rfl⟩
  retain_edges := by intro _ _ _ _ h; exact h
  interior_neighbour := by
    intro x y hx hp hnot hxy
    rw [C.real_mem_augmentedBoundary i f hm] at hx ⊢
    have nLeft (j : Fin 4) : x ≠ D.contact a (C.label j) := by
      refine Fin.cases (fun h => hp (Or.inl ⟨1, congrArg Sum.inl h.symm⟩)) (fun j h => ?_) j
      have he := C.page_other_endpoints hx (show a ≤ a from le_rfl) hab.le h
      exact hp (Or.inl ⟨2, congrArg Sum.inl (he.symm ▸ h.symm)⟩)
    have nRight (j : Fin 4) : x ≠ D.contact b (C.label j) := by
      refine Fin.cases (fun h => hp (Or.inr ⟨1, congrArg Sum.inl h.symm⟩)) (fun j h => ?_) j
      have he := C.page_other_endpoints hx hab.le (show b ≤ b from le_rfl) h
      exact hp (Or.inr ⟨2, congrArg Sum.inl (he.symm ▸ h.symm)⟩)
    exact C.page_contains_neighbour hx nLeft nRight (hmarks ▸ hnot) hxy
  outside := by
    let j := i + 1
    have hij : i ≠ j := by
      dsimp [j]
      fin_cases i <;> decide
    refine ⟨D.contact a (C.label j.succ), ?_⟩
    rw [C.real_mem_augmentedBoundary i f hm]
    exact C.leaf_outside_page hij (D.route hab.le (C.label j.succ)).start_mem_support

theorem augmentedPage_portalFourConnected [Finite V] (hG : IsSevenConnected G)
    (hm : 0 < m) (hmarks : range f = C.marks i) :
    (C.augmentedBoundary i f hm).PortalFourConnected :=
  fun _ => (C.augmentedPage i f hm hmarks).component_meets_endpoints hG

/-- The real exit marks, enumerated in the order of the spine walk. -/
theorem exists_ordered_marks (hne : (C.marks i).Nonempty) :
    ∃ (m : ℕ) (f : Fin m ↪ V) (hm : 0 < m),
      range f = C.marks i ∧
      ∀ ⦃j k : Fin m⦄, j < k →
        (C.augmentedBoundary i f hm).Before 1 (.inl (f j)) (.inl (f k)) := by
  classical
  let p := D.route hab.le (C.label 0)
  let S : Finset (Fin (p.length + 1)) :=
    Finset.univ.filter (fun r => p.getVert r.val ∈ C.marks i)
  have S_mem (r : Fin (p.length + 1)) : r ∈ S ↔ p.getVert r.val ∈ C.marks i := by
    simp [S]
  obtain ⟨x, hx⟩ := hne
  obtain ⟨k, hk, hkl⟩ := Walk.mem_support_iff_exists_getVert.mp hx.1
  have hm : 0 < S.card :=
    Finset.card_pos.mpr ⟨⟨k, Nat.lt_succ_of_le hkl⟩, (S_mem _).mpr (hk ▸ hx)⟩
  let e : Fin S.card ↪o Fin (p.length + 1) := S.orderEmbOfFin rfl
  let f : Fin S.card ↪ V := ⟨fun j => p.getVert (e j).val, fun {j k} h =>
    e.injective (Fin.ext ((D.route_isPath hab.le (C.label 0)).getVert_injOn
      (Nat.le_of_lt_succ (e j).isLt) (Nat.le_of_lt_succ (e k).isLt) h))⟩
  refine ⟨S.card, f, hm, ?_, ?_⟩
  · ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨j, rfl⟩
      exact (S_mem _).mp (Finset.orderEmbOfFin_mem S rfl j)
    · intro hz
      obtain ⟨r, hr, hrl⟩ := Walk.mem_support_iff_exists_getVert.mp hz.1
      have he : (⟨r, Nat.lt_succ_of_le hrl⟩ : Fin (p.length + 1)) ∈ range e := by
        rw [Finset.range_orderEmbOfFin]
        exact (S_mem _).mpr (hr ▸ hz)
      obtain ⟨j, hj⟩ := he
      exact ⟨j, (congrArg (fun r => p.getVert r.val) hj).trans hr⟩
  · intro j k hjk
    refine ⟨(e j).val, (e k).val, e.strictMono hjk, ?_, ?_, ?_⟩
    · change (e k).val ≤ (p.map (realHom G f)).length
      rw [Walk.length_map]
      exact Nat.le_of_lt_succ (e k).isLt
    · exact p.getVert_map _ _
    · exact p.getVert_map _ _

end IsolatedRailClaw

end Paper2
