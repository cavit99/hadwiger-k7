module

public import Paper2.HighTangle.LadderLift

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- The vertices of a walk, forgetting their multiplicities. -/
def walkVertices {x y : V} (P : G.Walk x y) : Set V := {v | v ∈ P.support}

/-- The internal vertices of a walk with given ends. -/
def walkInterior {x y : V} (P : G.Walk x y) : Set V :=
  walkVertices P \ {x, y}

private theorem take_vertices {x y : V} (P : G.Walk x y) {j : ℕ} (hj : j ≤ P.length) :
    walkVertices (P.take j) = P.getVert '' Iic j := by
  ext v
  change v ∈ (P.take j).support ↔ _
  have hlen : (P.take j).length = j := by simp [min_eq_left hj]
  rw [Walk.mem_support_iff_exists_getVert]
  constructor
  · rintro ⟨k, hk, hkl⟩
    rw [hlen] at hkl
    exact ⟨k, hkl, by simpa only [Walk.take_getVert, inf_eq_right.mpr hkl] using hk⟩
  · rintro ⟨k, hkl, hk⟩
    have hle : k ≤ j := hkl
    exact ⟨k, by simpa only [Walk.take_getVert, inf_eq_right.mpr hle] using hk, by rwa [hlen]⟩

private theorem drop_vertices {x y : V} (P : G.Walk x y) {i : ℕ} (hi : i ≤ P.length) :
    walkVertices (P.drop i) = P.getVert '' Icc i P.length := by
  ext v
  change v ∈ (P.drop i).support ↔ _
  rw [Walk.mem_support_iff_exists_getVert]
  constructor
  · rintro ⟨k, hk, hkl⟩
    rw [Walk.drop_length] at hkl
    exact ⟨i + k, ⟨by omega, by omega⟩, by simpa only [Walk.drop_getVert] using hk⟩
  · rintro ⟨k, ⟨hik, hkL⟩, rfl⟩
    refine ⟨k - i, ?_, by rw [Walk.drop_length]; omega⟩
    rw [Walk.drop_getVert, Nat.add_sub_of_le hik]

/-- The linear interval on the cycle, including its ends. -/
def cycleInterval {v : V} (C : G.Walk v v) (i j : ℕ) : Set V :=
  C.getVert '' Icc i j

/-- The complementary closed arc on the cycle. -/
def cycleComplementArc {v : V} (C : G.Walk v v) (i j : ℕ) : Set V :=
  C.getVert '' ({k | k < C.length ∧ (k ≤ i ∨ j ≤ k)} : Set ℕ)

private def walkSegment {a b : V} (C : G.Walk a b) {i j : ℕ} (hij : i ≤ j) :
    G.Walk (C.getVert i) (C.getVert j) :=
  ((C.take j).drop i).copy (by rw [Walk.take_getVert, inf_eq_right.mpr hij]) rfl

private theorem walkSegment_vertices {a b : V} (C : G.Walk a b) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ C.length) : walkVertices (walkSegment C hij) = C.getVert '' Icc i j := by
  have hlen : (C.take j).length = j := by simp [min_eq_left hj]
  have hei : i ≤ (C.take j).length := by rwa [hlen]
  rw [show walkVertices (walkSegment C hij) = walkVertices ((C.take j).drop i) by
    ext x; simp only [walkVertices, walkSegment, Walk.support_copy, mem_ofPred_eq]]
  rw [drop_vertices _ hei, hlen]
  apply Set.image_congr
  exact fun k hk => by rw [Walk.take_getVert, inf_eq_right.mpr hk.2]

private theorem cycleComplement_vertices {v : V} (C : G.Walk v v) {i j : ℕ}
    (hij : i < j) (hj : j < C.length) :
    walkVertices ((C.drop j).append (C.take i)) = cycleComplementArc C i j := by
  ext x
  change x ∈ ((C.drop j).append (C.take i)).support ↔ _
  rw [Walk.mem_support_append_iff]
  change x ∈ walkVertices (C.drop j) ∪ walkVertices (C.take i) ↔ _
  rw [drop_vertices _ hj.le, take_vertices _ (hij.le.trans hj.le)]
  constructor
  · rintro (⟨k, ⟨hk, hkl⟩, rfl⟩ | ⟨k, hk, rfl⟩)
    · by_cases h : k = C.length
      · subst k
        exact ⟨0, ⟨by omega, Or.inl (Nat.zero_le _)⟩, by simp⟩
      · exact ⟨k, ⟨lt_of_le_of_ne hkl h, Or.inr hk⟩, rfl⟩
    · exact ⟨k, ⟨hk.trans_lt (hij.trans hj), Or.inl hk⟩, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact hk.2.elim (fun h => Or.inr ⟨k, h, rfl⟩)
      (fun h => Or.inl ⟨k, ⟨h, hk.1.le⟩, rfl⟩)

/-- Positions before the final repeated vertex of a cycle are distinct. -/
theorem cycle_vertex_inj {v : V} {C : G.Walk v v} (hC : C.IsCycle)
    {i j : ℕ} (hi : i < C.length) (hj : j < C.length) (h : C.getVert i = C.getVert j) : i = j :=
  hC.getVert_injOn' (by change i ≤ C.length - 1; omega) (by change j ≤ C.length - 1; omega) h

/-- Rebase a cycle at an indexed vertex, preserving the indices after that
vertex up to a common shift. -/
theorem rotate_cycle_at_index {v : V} (C : G.Walk v v) (hc : C.IsCycle)
    {i : ℕ} (hi : i < C.length) :
    ∃ D : G.Walk (C.getVert i) (C.getVert i), D.IsCycle ∧ D.length = C.length ∧
      walkVertices D = walkVertices C ∧
      ∀ j, i ≤ j → j < C.length → D.getVert (j - i) = C.getVert j := by
  classical
  have hv := C.getVert_mem_support i
  let D := C.rotate (C.getVert i) hv
  have hsplit : (C.takeUntil _ hv).length = i := by
    have hle : (C.takeUntil _ hv).length ≤ i :=
      le_of_not_gt fun h => C.getVert_lt_length_takeUntil_ne hv h rfl
    exact cycle_vertex_inj hc (hle.trans_lt hi) hi (C.getVert_length_takeUntil hv)
  have hdrop : (C.dropUntil _ hv).length = C.length - i := by
    have hm := congrArg Walk.length (C.take_spec hv)
    rw [Walk.length_append, hsplit] at hm
    omega
  refine ⟨D, hc.rotate _, Walk.length_rotate ..,
    Set.ext (fun _ => Walk.mem_support_rotate_iff ..), ?_⟩
  intro j hij hj
  change ((C.dropUntil _ hv).append (C.takeUntil _ hv)).getVert (j - i) = C.getVert j
  have hj' : j - i < (C.dropUntil _ hv).length := by rw [hdrop]; omega
  simp only [Walk.getVert_append, hj', ↓reduceIte]
  have hm := congrArg (fun W : G.Walk v v => W.getVert j) (C.take_spec hv)
  have hnot : ¬ j < i := not_lt_of_ge hij
  simp only [Walk.getVert_append, hsplit, hnot, ↓reduceIte] at hm
  exact hm

private theorem comp_path {v : V} {C : G.Walk v v} (hC : C.IsCycle) {i j : ℕ}
    (hij : i < j) (hj : j < C.length) : ((C.drop j).append (C.take i)).IsPath := by
  apply append_isPath (hC.isPath_drop (by omega)) (hC.isPath_take (hij.trans hj))
  intro x hx hy
  change x ∈ walkVertices (C.drop j) at hx
  change x ∈ walkVertices (C.take i) at hy
  rw [drop_vertices _ hj.le] at hx
  rw [take_vertices _ (hij.le.trans hj.le)] at hy
  obtain ⟨k, ⟨hk, hkL⟩, rfl⟩ := hx
  obtain ⟨l, hl, he⟩ := hy
  by_cases h : k = C.length
  · simp [h]
  · have hEq := cycle_vertex_inj hC (lt_of_le_of_ne hkL h) (show l < C.length from
      (show l ≤ i from hl).trans_lt (hij.trans hj)) he.symm
    have : l ≤ i := hl
    omega

/-- The vertices of a segment of a simple path are the image of the closed
index interval between its ends. -/
theorem indexed_path_segment {a b : V} (C : G.Walk a b) (hC : C.IsPath) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ C.length) :
    ∃ A : G.Walk (C.getVert i) (C.getVert j), A.IsPath ∧ walkVertices A = C.getVert '' Icc i j := by
  refine ⟨walkSegment C hij, ?_, walkSegment_vertices C hij hj⟩
  rw [Walk.isPath_def, walkSegment, Walk.support_copy]
  exact ((hC.take j).drop i).support_nodup

/-- An indexed segment uses only edges of the original path. -/
theorem indexed_path_segment_with_edges {a b : V} (C : G.Walk a b) (hC : C.IsPath) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ C.length) :
    ∃ A : G.Walk (C.getVert i) (C.getVert j), A.IsPath ∧
      walkVertices A = C.getVert '' Icc i j ∧ A.edgeSet ⊆ C.edgeSet := by
  refine ⟨walkSegment C hij, ?_, walkSegment_vertices C hij hj, ?_⟩
  · rw [Walk.isPath_def, walkSegment, Walk.support_copy]
    exact ((hC.take j).drop i).support_nodup
  · intro e he
    change e ∈ (walkSegment C hij).edges at he
    rw [walkSegment, Walk.edges_copy, Walk.edges_drop, Walk.edges_take] at he
    exact List.mem_of_mem_take (List.mem_of_mem_drop he)

/-- The increasing arc between two cycle positions keeps the relative
indices of all its vertices. -/
theorem indexed_cycle_arc {v : V} (C : G.Walk v v) (hC : C.IsCycle) {i j : ℕ}
    (hij : i ≤ j) (hj : j < C.length) :
    ∃ A : G.Walk (C.getVert i) (C.getVert j), A.IsPath ∧ A.length = j - i ∧
      (∀ k ≤ A.length, A.getVert k = C.getVert (i + k)) ∧ walkVertices A = cycleInterval C i j := by
  let A := walkSegment C hij
  have hlen : A.length = j - i := by
    simp [A, walkSegment, min_eq_left hj.le]
  refine ⟨A, ?_, hlen, ?_, walkSegment_vertices C hij hj.le⟩
  · rw [show A = walkSegment C hij from rfl, Walk.isPath_def, walkSegment, Walk.support_copy]
    exact ((hC.isPath_take hj).drop i).support_nodup
  · intro k hk
    have hik : i + k ≤ j := by omega
    simp [A, walkSegment, Walk.drop_getVert, Walk.take_getVert, inf_eq_right.mpr hik]

/-- Cutting a cycle at two ordered positions gives both directed arcs,
with their full sets of vertices. -/
theorem cycle_arcs {v : V} (C : G.Walk v v) (hC : C.IsCycle) {i j : ℕ}
    (hij : i < j) (hj : j < C.length) :
    (∃ A : G.Walk (C.getVert i) (C.getVert j), A.IsPath ∧
      walkVertices A = cycleInterval C i j) ∧
    (∃ B : G.Walk (C.getVert j) (C.getVert i), B.IsPath ∧
      walkVertices B = cycleComplementArc C i j) := by
  obtain ⟨P, hP, _, _, hv⟩ := indexed_cycle_arc C hC hij.le hj
  exact ⟨⟨P, hP, hv⟩, (C.drop j).append (C.take i), comp_path hC hij hj,
    cycleComplement_vertices C hij hj⟩

/-- A walk containing a vertex other than its two ends has at least two edges. -/
theorem proper_length_of_three {a b : V} {P : G.Walk a b} {x : V}
    (hx : x ∈ P.support) (ha : x ≠ a) (hb : x ≠ b) : 1 < P.length := by
  obtain ⟨k, hk, hkL⟩ := Walk.mem_support_iff_exists_getVert.1 hx
  have h₀ : k ≠ 0 := fun h => ha (by simpa [h] using hk.symm)
  have he : k ≠ P.length := fun h => hb (by simpa [h] using hk.symm)
  omega

/-- Two paths with the same ends and disjoint interiors form a cycle when at least
one path has an internal vertex. -/
theorem join_isCycle {a b : V} {P : G.Walk a b} {Q : G.Walk b a}
    (hP : P.IsPath) (hQ : Q.IsPath) (h : Disjoint (walkInterior P) (walkInterior Q))
    (hlen : 1 < P.length ∨ 1 < Q.length) : (P.append Q).IsCycle := by
  apply hP.isCycle_append hQ _ hlen
  intro x hx hy
  have hpNot : x ≠ a := by
    intro he
    subst x
    have hn := hP.support_nodup
    rw [← P.cons_tail_support, List.nodup_cons] at hn
    exact hn.1 hx
  have hqNot : x ≠ b := by
    intro he
    subst x
    have hn := hQ.support_nodup
    rw [← Q.cons_tail_support, List.nodup_cons] at hn
    exact hn.1 hy
  exact Set.disjoint_left.1 h
    ⟨List.mem_of_mem_tail hx, fun hmem => hmem.elim hpNot hqNot⟩
    ⟨List.mem_of_mem_tail hy, fun hmem => hmem.elim hqNot hpNot⟩

/-- The two cycle splices across a detour. Each resulting vertex set is
exactly the chosen closed arc together with the detour. -/
theorem cycles_from_detour {v : V} (C : G.Walk v v) (hC : C.IsCycle)
    {i j : ℕ} (hij : i < j) (hj : j < C.length)
    (P : G.Walk (C.getVert i) (C.getVert j)) (hp : P.IsPath)
    (hd : Disjoint (walkInterior P) (walkVertices C))
    (hin : (cycleInterval C i j \ {C.getVert i, C.getVert j}).Nonempty ∨ 1 < P.length)
    (hout : (cycleComplementArc C i j \ {C.getVert i, C.getVert j}).Nonempty ∨ 1 < P.length) :
    (∃ C' : G.Walk (C.getVert i) (C.getVert i),
        C'.IsCycle ∧ walkVertices C' = cycleInterval C i j ∪ walkVertices P) ∧
      (∃ C' : G.Walk (C.getVert i) (C.getVert i),
        C'.IsCycle ∧ walkVertices C' = walkVertices P ∪ cycleComplementArc C i j) := by
  obtain ⟨⟨A, hApath, hA⟩, ⟨B, hBpath, hB⟩⟩ := cycle_arcs C hC hij hj
  have subA : walkVertices A ⊆ walkVertices C := by
    rw [hA]
    rintro x ⟨k, hk, rfl⟩
    exact C.getVert_mem_support k
  have subB : walkVertices B ⊆ walkVertices C := by
    rw [hB]
    rintro x ⟨k, hk, rfl⟩
    exact C.getVert_mem_support k
  have hPr (x : V) : x ∈ P.reverse.support ↔ x ∈ P.support := by simp
  have intPr : walkInterior P.reverse = walkInterior P := by
    ext x
    simp only [walkInterior, walkVertices, mem_sdiff, mem_ofPred_eq, hPr, mem_insert_iff,
      mem_singleton_iff, or_comm]
  have hAlen : 1 < A.length ∨ 1 < P.reverse.length := by
    rcases hin with ⟨x, hxA, hxEnds⟩ | h
    · exact Or.inl (proper_length_of_three (show x ∈ walkVertices A from hA.symm ▸ hxA)
        (fun h => hxEnds (Or.inl h)) (fun h => hxEnds (Or.inr h)))
    · exact Or.inr (by simpa using h)
  have hBlen : 1 < P.length ∨ 1 < B.length := by
    rcases hout with ⟨y, hyB, hyEnds⟩ | h
    · exact Or.inr (proper_length_of_three (show y ∈ walkVertices B from hB.symm ▸ hyB)
        (fun h => hyEnds (Or.inr h)) (fun h => hyEnds (Or.inl h)))
    · exact Or.inl h
  constructor
  · refine ⟨A.append P.reverse, join_isCycle hApath hp.reverse ?_ hAlen, ?_⟩
    · rw [intPr]
      exact hd.symm.mono_left (sdiff_subset.trans subA)
    · ext w
      rw [show w ∈ walkVertices (A.append P.reverse) ↔
        w ∈ walkVertices A ∪ walkVertices P by
          exact (Walk.mem_support_append_iff _ _).trans (or_congr Iff.rfl (hPr w))]
      rw [hA]
  · refine ⟨P.append B, join_isCycle hp hBpath (hd.mono_right (sdiff_subset.trans subB))
      hBlen, ?_⟩
    ext w
    change w ∈ (P.append B).support ↔ _
    rw [Walk.mem_support_append_iff]
    exact or_congr Iff.rfl (show w ∈ walkVertices B ↔ _ by rw [hB])

/-- Both pieces of a path cut at a vertex share only that vertex. -/
theorem split_path_contact [DecidableEq V] {a b z v : V} {P : G.Walk a b} (hP : P.IsPath)
    (hz : z ∈ P.support) (hvL : v ∈ (P.takeUntil z hz).support)
    (hvR : v ∈ (P.dropUntil z hz).support) : v = z := by
  by_contra hne
  have hnodup := hP.support_nodup
  rw [← P.take_spec hz, Walk.support_append, List.nodup_append'] at hnodup
  have hvR' : v ∈ (P.dropUntil z hz).support.tail := by
    rw [← Walk.cons_tail_support, List.mem_cons] at hvR
    exact hvR.resolve_left hne
  exact hnodup.2.2 hvL hvR'


end Paper2.HighTangle
