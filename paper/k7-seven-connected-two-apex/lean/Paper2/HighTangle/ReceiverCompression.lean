module

public import Paper2.HighTangle.ReceiverPolygonalRegistration

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.Surface

variable {ι V : Type} {G : SimpleGraph V}

/-- A path family whose junctions are all retained, with at most one
further retained vertex per original path. Unordered endpoint pairs
identify the new pieces, so they define a simple template graph. -/
structure ReceiverCompressedPieces (a b : ι → V) (P : ∀ i, G.Walk (a i) (b i)) where
  vertices : Set V
  finite : vertices.Finite
  ends_le : range a ∪ range b ⊆ vertices
  card_le : vertices.ncard ≤ 3 * Nat.card ι
  index : Type
  first : index → V
  last : index → V
  walk : ∀ j, G.Walk (first j) (last j)
  path : ∀ j, (walk j).IsPath
  nontrivial : ∀ j, first j ≠ last j
  first_mem : ∀ j, first j ∈ vertices
  last_mem : ∀ j, last j ∈ vertices
  uniquely_named : Function.Injective (fun j => s(first j, last j))
  meets_vertices : ∀ j x, x ∈ (walk j).support → x ∈ vertices → x = first j ∨ x = last j
  meetings : ∀ j k, j ≠ k → ∀ x, x ∈ (walk j).support → x ∈ (walk k).support → x ∈ vertices
  coverage : (⋃ j, walkVertices (walk j)) = ⋃ i, walkVertices (P i)
  parent : index → ι
  owned_vertices : ∀ i, (⋃ j, ⋃ (_ : parent j = i), walkVertices (walk j)) = walkVertices (P i)
  owned_edges : ∀ i, (⋃ j, ⋃ (_ : parent j = i), (walk j).edgeSet) = (P i).edgeSet
  parent_distinct : ∀ i, a i ≠ b i
  route : ∀ i,
    (∃ j, first j = a i ∧ last j = b i ∧ ∀ l, parent l = i ↔ l = j) ∨
    (∃ j k, first j = a i ∧ last j = first k ∧ last k = b i ∧
      ∀ l, parent l = i ↔ l = j ∨ l = k)
  literal_edge : ∀ j, first j ∈ range a ∪ range b → last j ∈ range a ∪ range b →
    s(first j, last j) ∈ (walk j).edgeSet

private theorem receiver_split_pieces_meet {a b c : V} (P : G.Walk a b) (hP : P.IsPath)
    [DecidableEq V] (hc : c ∈ P.support) {x : V}
    (left : x ∈ (P.takeUntil c hc).support) (right : x ∈ (P.dropUntil c hc).support) : x = c := by
  have disjoint : ((P.takeUntil c hc).support).Disjoint (P.dropUntil c hc).support.tail := by
    apply List.disjoint_of_nodup_append
    rw [← Walk.support_append, P.take_spec hc]
    exact hP.support_nodup
  rw [← (P.dropUntil c hc).cons_tail_support, List.mem_cons] at right
  exact right.elim id (fun h => (disjoint left h).elim)

/-- Retain the original ends and one internal representative on every
piece of length at least two. Splitting only at those representatives
keeps the exact union and avoids parallel edges under compression. -/
theorem compress_receiver_path_family [Finite ι] (a b : ι → V) (P : ∀ i, G.Walk (a i) (b i))
    (hP : ∀ i, (P i).IsPath) (hab : ∀ i, a i ≠ b i)
    (meet : ∀ i j, i ≠ j → ∀ x, x ∈ (P i).support → x ∈ (P j).support →
      (x = a i ∨ x = b i) ∧ (x = a j ∨ x = b j))
    (edgeApart : Pairwise fun i j => Disjoint {e | e ∈ (P i).edges} {e | e ∈ (P j).edges}) :
    Nonempty (ReceiverCompressedPieces a b P) := by
  classical
  let isLong := {i : ι | 2 ≤ (P i).length}
  let mid (i : ι) := (P i).getVert 1
  let T := (range a ∪ range b) ∪ mid '' isLong
  have endIn (i : ι) : a i ∈ T ∧ b i ∈ T :=
    ⟨Or.inl (Or.inl (mem_range_self i)), Or.inl (Or.inr (mem_range_self i))⟩
  have midIn (i : ι) (hi : i ∈ isLong) : mid i ∈ T := Or.inr ⟨i, hi, rfl⟩
  have midMem (i : ι) : mid i ∈ (P i).support := (P i).getVert_mem_support 1
  have midNotEnd (i : ι) (hi : i ∈ isLong) : mid i ≠ a i ∧ mid i ≠ b i := by
    change 2 ≤ (P i).length at hi
    constructor <;> intro eq
    · have h := (hP i).getVert_injOn (show 1 ≤ (P i).length by omega)
        (show 0 ≤ (P i).length by omega) (eq.trans (P i).getVert_zero.symm)
      omega
    · have h := (hP i).getVert_injOn (show 1 ≤ (P i).length by omega)
        (show (P i).length ≤ (P i).length from le_rfl) (eq.trans (P i).getVert_length.symm)
      omega
  let left (i : ι) := (P i).takeUntil (mid i) (midMem i)
  let right (i : ι) := (P i).dropUntil (mid i) (midMem i)
  have splitMeet {i : ι} {x : V} (hl : x ∈ (left i).support) (hr : x ∈ (right i).support) :
      x = mid i := receiver_split_pieces_meet (P i) (hP i) (midMem i) hl hr
  let J := ι ⊕ isLong
  let parent : J → ι := Sum.elim id Subtype.val
  let u : J → V := Sum.elim a (fun i => mid i.val)
  let v : J → V := Sum.elim (fun i => if i ∈ isLong then mid i else b i) (fun i => b i.val)
  have longEnd (i : ι) (hi : i ∈ isLong) : v (.inl i) = mid i := ite_eq_left hi
  have shortEnd (i : ι) (hi : i ∉ isLong) : v (.inl i) = b i := ite_eq_right hi
  have start (i : ι) : a i = u (.inl i) := rfl
  let longWalk (i : ι) (hi : i ∈ isLong) : G.Walk (u (.inl i)) (v (.inl i)) :=
    (left i).copy (start i) (longEnd i hi).symm
  let shortWalk (i : ι) (hi : i ∉ isLong) : G.Walk (u (.inl i)) (v (.inl i)) :=
    (P i).copy (start i) (shortEnd i hi).symm
  let Q : ∀ j : J, G.Walk (u j) (v j)
    | .inl i => if hi : i ∈ isLong then longWalk i hi else shortWalk i hi
    | .inr i => right i.val
  have longSupport (i : ι) (hi : i ∈ isLong) : (Q (.inl i)).support = (left i).support := by
    have eq : Q (.inl i) = longWalk i hi := dite_eq_left hi
    exact (congrArg (fun W : G.Walk (u (.inl i)) (v (.inl i)) => W.support) eq).trans
      ((left i).support_copy (start i) (longEnd i hi).symm)
  have shortSupport (i : ι) (hi : i ∉ isLong) : (Q (.inl i)).support = (P i).support := by
    have eq : Q (.inl i) = shortWalk i hi := dite_eq_right hi
    exact (congrArg (fun W : G.Walk (u (.inl i)) (v (.inl i)) => W.support) eq).trans
      ((P i).support_copy (start i) (shortEnd i hi).symm)
  have longEdges (i : ι) (hi : i ∈ isLong) : (Q (.inl i)).edgeSet = (left i).edgeSet := by
    rw [show Q (.inl i) = longWalk i hi from dite_eq_left hi]
    change {e | e ∈ ((left i).copy _ _).edges} = {e | e ∈ (left i).edges}
    rw [Walk.edges_copy]
  have shortEdges (i : ι) (hi : i ∉ isLong) : (Q (.inl i)).edgeSet = (P i).edgeSet := by
    rw [show Q (.inl i) = shortWalk i hi from dite_eq_right hi]
    change {e | e ∈ ((P i).copy _ _).edges} = {e | e ∈ (P i).edges}
    rw [Walk.edges_copy]
  have pathQ (j : J) : (Q j).IsPath := by
    rw [Walk.isPath_def]
    rcases j with i | i
    · by_cases hl : i ∈ isLong
      · rw [longSupport i hl]
        exact ((hP i).takeUntil (midMem i)).support_nodup
      · rw [shortSupport i hl]
        exact (hP i).support_nodup
    · exact ((hP i.val).dropUntil (midMem i.val)).support_nodup
  have inParent (j : J) (x : V) (hx : x ∈ (Q j).support) : x ∈ (P (parent j)).support := by
    rcases j with i | i
    · by_cases h : i ∈ isLong
      · rw [longSupport i h] at hx
        exact (P i).support_takeUntil_subset_support (midMem i) hx
      · exact shortSupport i h ▸ hx
    · exact (P i.val).support_dropUntil_subset_support (midMem i.val) hx
  have distinctEnds (j : J) : u j ≠ v j := by
    rcases j with i | i
    · by_cases hl : i ∈ isLong
      · exact (longEnd i hl).symm ▸ (midNotEnd i hl).1.symm
      · exact (shortEnd i hl).symm ▸ hab i
    · exact (midNotEnd i.val i.property).2
  have tailIn (j : J) : v j ∈ T := by
    rcases j with i | i
    · by_cases hl : i ∈ isLong
      · exact (longEnd i hl).symm ▸ midIn i hl
      · exact (shortEnd i hl).symm ▸ (endIn i).2
    · exact (endIn i.val).2
  have rawTouches (i : ι) (x : V) (hx : x ∈ (P i).support) (hT : x ∈ T) :
      x = a i ∨ x = b i ∨ (i ∈ isLong ∧ x = mid i) := by
    have fromEnd (k : ι) (hk : x = a k ∨ x = b k) : x = a i ∨ x = b i := by
      by_cases he : i = k
      · subst k
        exact hk
      · exact (meet i k he x hx (hk.elim (fun eq => eq.symm ▸ (P k).start_mem_support)
          (fun eq => eq.symm ▸ (P k).end_mem_support))).1
    rcases hT with (⟨k, hk⟩ | ⟨k, hk⟩) | ⟨k, hk, hm⟩
    · exact (fromEnd k (Or.inl hk.symm)).imp id Or.inl
    · exact (fromEnd k (Or.inr hk.symm)).imp id Or.inl
    · by_cases he : i = k
      · subst k
        exact Or.inr (Or.inr ⟨hk, hm.symm⟩)
      · have h := (meet i k he x hx (hm ▸ midMem k)).2
        exact (h.elim (fun eq => (midNotEnd k hk).1 (hm.trans eq))
          (fun eq => (midNotEnd k hk).2 (hm.trans eq))).elim
  have chosenTouches (j : J) (x : V) (hx : x ∈ (Q j).support) (hT : x ∈ T) : x = u j ∨ x = v j := by
    have h := rawTouches (parent j) x (inParent j x hx) hT
    rcases j with i | i
    · by_cases hl : i ∈ isLong
      · rw [longSupport i hl] at hx
        have hv := longEnd i hl
        rcases h with h | h | ⟨_, h⟩
        · exact Or.inl h
        · have hxmid := splitMeet hx (h.symm ▸ (right i).end_mem_support)
          exact ((midNotEnd i hl).2 (hxmid.symm.trans h)).elim
        · exact Or.inr (h.trans hv.symm)
      · have hv := shortEnd i hl
        rcases h with h | h | ⟨hp, _⟩
        · exact Or.inl h
        · exact Or.inr (h.trans hv.symm)
        · exact (hl hp).elim
    · rcases h with h | h | ⟨_, h⟩
      · have hxmid := splitMeet (h.symm ▸ (left i.val).start_mem_support) hx
        exact ((midNotEnd i.val i.property).1 (hxmid.symm.trans h)).elim
      · exact Or.inr h
      · exact Or.inl h
  have sameParent {j k : J} (hp : parent j = parent k) (hne : j ≠ k)
      {x : V} (hj : x ∈ (Q j).support) (hk : x ∈ (Q k).support) : x = mid (parent j) := by
    rcases j with i | i <;> rcases k with l | l
    · exact (hne (congrArg Sum.inl hp)).elim
    · change i = l.val at hp
      subst i
      exact splitMeet (longSupport l.val l.property ▸ hj) hk
    · change i.val = l at hp
      subst l
      exact splitMeet (longSupport i.val i.property ▸ hk) hj
    · exact (hne (congrArg Sum.inr (Subtype.ext hp))).elim
  have meetings (j k : J) (hne : j ≠ k) (x : V) (hj : x ∈ (Q j).support) (hk : x ∈ (Q k).support) :
      x ∈ T := by
    by_cases hp : parent j = parent k
    · have hx := sameParent hp hne hj hk
      rcases j with i | i <;> rcases k with l | l
      · exact (hne (congrArg Sum.inl hp)).elim
      · exact hx.symm ▸ hp.symm ▸ midIn l.val l.property
      · exact hx.symm ▸ midIn i.val i.property
      · exact (hne (congrArg Sum.inr (Subtype.ext hp))).elim
    · rcases (meet _ _ hp x (inParent j x hj) (inParent k x hk)).1 with h | h
      · exact h.symm ▸ (endIn (parent j)).1
      · exact h.symm ▸ (endIn (parent j)).2
  have indexInj : Function.Injective (fun j : J => s(u j, v j)) := by
    intro j k eq
    change s(u j, v j) = s(u k, v k) at eq
    by_contra hne
    have endpoints {x : V} (hx : x = u j ∨ x = v j) : x ∈ (Q k).support := by
      have hk : x ∈ s(u k, v k) := eq ▸ (Sym2.mem_iff.2 hx)
      exact (Sym2.mem_iff.1 hk).elim (fun he => he.symm ▸ (Q k).start_mem_support)
        (fun he => he.symm ▸ (Q k).end_mem_support)
    have differentParent : parent j ≠ parent k := by
      intro hp
      exact distinctEnds j ((sameParent hp hne (Q j).start_mem_support (endpoints (Or.inl rfl))).trans
        (sameParent hp hne (Q j).end_mem_support (endpoints (Or.inr rfl))).symm)
    have short {j k : J} (hd : parent j ≠ parent k) (he : s(u j, v j) = s(u k, v k)) :
        parent j ∉ isLong := by
      intro hl
      have belongs : mid (parent j) ∈ s(u j, v j) := by
        apply Sym2.mem_iff.2
        rcases j with i | i
        · exact Or.inr (longEnd i hl).symm
        · exact Or.inl rfl
      have qmem (l : J) {x : V} (hm : x ∈ s(u l, v l)) : x ∈ (Q l).support :=
        (Sym2.mem_iff.1 hm).elim (fun eq => eq.symm ▸ (Q l).start_mem_support)
          (fun eq => eq.symm ▸ (Q l).end_mem_support)
      have hend := (meet _ _ hd _ (midMem _) (inParent k _ (qmem k (he ▸ belongs)))).1
      exact hend.elim (midNotEnd _ hl).1 (midNotEnd _ hl).2
    have shortEdge (j : J) (hj : parent j ∉ isLong) : s(u j, v j) ∈ (P (parent j)).edges := by
      rcases j with i | i
      · have hpos : (P i).length ≠ 0 := fun h => hab i (Walk.eq_of_length_eq_zero h)
        have hlong : ¬ 2 ≤ (P i).length := hj
        have hlen : (P i).length = 1 := by omega
        have hv := shortEnd i hj
        refine ((P i).mk_mem_edges_iff_exists).2 ⟨0, by omega, ?_⟩
        change s((P i).getVert 0, (P i).getVert 1) = s(a i, v (.inl i))
        have endAt : (P i).getVert 1 = b i := by rw [← hlen, Walk.getVert_length]
        rw [Walk.getVert_zero, endAt, hv]
      · exact (hj i.property).elim
    have other : s(u j, v j) ∈ (P (parent k)).edges := by
      rw [eq]
      exact shortEdge k (short differentParent.symm eq.symm)
    exact Set.disjoint_left.1 (edgeApart differentParent) (shortEdge j (short differentParent eq)) other
  have coverage : (⋃ j, walkVertices (Q j)) = ⋃ i, walkVertices (P i) := by
    apply subset_antisymm
    · rintro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨parent j, inParent j x hj⟩
    · rintro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      by_cases h : i ∈ isLong
      · have hsplit := (P i).take_spec (midMem i)
        change (left i).append (right i) = P i at hsplit
        change x ∈ (P i).support at hi
        rw [← hsplit, Walk.mem_support_append_iff] at hi
        exact hi.elim (fun h' => mem_iUnion.2 ⟨.inl i,
          show x ∈ (Q (.inl i)).support from (longSupport i h).symm ▸ h'⟩)
          (fun h' => mem_iUnion.2 ⟨.inr ⟨i, h⟩, h'⟩)
      · exact mem_iUnion.2 ⟨.inl i,
          show x ∈ (Q (.inl i)).support from (shortSupport i h).symm ▸ hi⟩
  have select_parent {Y : Type} (f : J → Set Y) (i : ι) :
      (⋃ j, ⋃ (_ : parent j = i), f j) =
        f (.inl i) ∪ ⋃ h : i ∈ isLong, f (.inr ⟨i, h⟩) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      obtain ⟨eq, hm⟩ := mem_iUnion.1 hj
      rcases j with j | j
      · change j = i at eq
        subst j
        exact Or.inl hm
      · rcases j with ⟨j, h⟩
        change j = i at eq
        subst j
        exact Or.inr (mem_iUnion.2 ⟨h, hm⟩)
    · rintro (hx | hx)
      · exact mem_iUnion.2 ⟨.inl i, mem_iUnion.2 ⟨rfl, hx⟩⟩
      · obtain ⟨h, hx⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨.inr ⟨i, h⟩, mem_iUnion.2 ⟨rfl, hx⟩⟩
  have ownedV (i : ι) : (⋃ j, ⋃ (_ : parent j = i), walkVertices (Q j)) = walkVertices (P i) := by
    rw [select_parent]
    by_cases h : i ∈ isLong
    · have u : (⋃ h' : i ∈ isLong, walkVertices (Q (.inr ⟨i, h'⟩))) = walkVertices (right i) := by
        ext z
        exact ⟨fun hz => (mem_iUnion.1 hz).elim (fun _ hz => hz), fun hz => mem_iUnion.2 ⟨h, hz⟩⟩
      rw [u]
      ext x
      have hsplit := (P i).take_spec (midMem i)
      change (left i).append (right i) = P i at hsplit
      simp only [mem_union, walkVertices, mem_ofPred_eq, longSupport i h]
      rw [← hsplit, Walk.mem_support_append_iff]
    · let _ : IsEmpty (i ∈ isLong) := ⟨h⟩
      have eq : walkVertices (Q (.inl i)) = walkVertices (P i) := by simp only [walkVertices, shortSupport i h]
      rw [iUnion_of_empty, union_empty, eq]
  have ownedE (i : ι) : (⋃ j, ⋃ (_ : parent j = i), (Q j).edgeSet) = (P i).edgeSet := by
    rw [select_parent]
    by_cases h : i ∈ isLong
    · have u : (⋃ h' : i ∈ isLong, (Q (.inr ⟨i, h'⟩)).edgeSet) = (right i).edgeSet := by
        ext z
        exact ⟨fun hz => (mem_iUnion.1 hz).elim (fun _ hz => hz), fun hz => mem_iUnion.2 ⟨h, hz⟩⟩
      rw [longEdges i h, u, ← Walk.edgeSet_append]
      exact congrArg Walk.edgeSet ((P i).take_spec (midMem i))
    · let _ : IsEmpty (i ∈ isLong) := ⟨h⟩
      rw [iUnion_of_empty, union_empty, shortEdges i h]
  have routes (i : ι) :
      (∃ j, u j = a i ∧ v j = b i ∧ ∀ l, parent l = i ↔ l = j) ∨
      (∃ j k, u j = a i ∧ v j = u k ∧ v k = b i ∧ ∀ l, parent l = i ↔ l = j ∨ l = k) := by
    by_cases h : i ∈ isLong
    · refine Or.inr ⟨.inl i, .inr ⟨i, h⟩, rfl, longEnd i h, rfl, ?_⟩
      intro l
      cases l with
      | inl l => exact ⟨fun e => Or.inl (congrArg Sum.inl e),
          fun e => e.elim Sum.inl.inj (fun h => (Sum.inl_ne_inr h).elim)⟩
      | inr l => exact ⟨fun e => Or.inr (congrArg Sum.inr (Subtype.ext e)),
          fun e => e.elim (fun h => (Sum.inr_ne_inl h).elim) (fun h => congrArg Subtype.val (Sum.inr.inj h))⟩
    · refine Or.inl ⟨.inl i, rfl, shortEnd i h, ?_⟩
      intro l
      cases l with
      | inl l => exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
      | inr l => exact ⟨fun hl => (h (hl ▸ l.2)).elim, fun e => (Sum.inr_ne_inl e).elim⟩
  have midFresh (i : ι) (h : i ∈ isLong) : mid i ∉ range a ∪ range b := by
    rintro (⟨j, eq⟩ | ⟨j, eq⟩)
    · by_cases same : i = j
      · subst j
        exact (midNotEnd i h).1 eq.symm
      · obtain ⟨h₁, _⟩ := meet i j same (mid i) (midMem i) (eq ▸ (P j).start_mem_support)
        exact h₁.elim (midNotEnd i h).1 (midNotEnd i h).2
    · by_cases same : i = j
      · subst j
        exact (midNotEnd i h).2 eq.symm
      · obtain ⟨h₁, _⟩ := meet i j same (mid i) (midMem i) (eq ▸ (P j).end_mem_support)
        exact h₁.elim (midNotEnd i h).1 (midNotEnd i h).2
  have literal (j : J) (hf : u j ∈ range a ∪ range b) (hl : v j ∈ range a ∪ range b) :
      s(u j, v j) ∈ (Q j).edgeSet := by
    rcases j with i | i
    · have notLong : i ∉ isLong := fun h => midFresh i h (longEnd i h ▸ hl)
      rw [shortEdges i notLong, shortEnd i notLong]
      have pos := Walk.not_nil_iff_lt_length.1 ((P i).not_nil_of_ne (hab i))
      have len : (P i).length = 1 := by change ¬ 2 ≤ (P i).length at notLong; omega
      change s(a i, b i) ∈ (P i).edges
      refine (P i).mk_mem_edges_iff_exists.2 ⟨0, pos, ?_⟩
      rw [Walk.getVert_zero, Nat.zero_add, ← len, Walk.getVert_length]
    · exact (midFresh i.val i.2 hf).elim
  have finT : T.Finite := ((finite_range a).union (finite_range b)).union ((Set.toFinite isLong).image mid)
  have range_le (f : ι → V) : (range f).ncard ≤ Nat.card ι := by
    rw [← image_univ, ← ncard_univ]
    exact ncard_image_le
  have cardT : T.ncard ≤ 3 * Nat.card ι := by
    have a₀ := ncard_union_le (range a ∪ range b) (mid '' isLong)
    have a₁ := ncard_union_le (range a) (range b)
    have imageBound : (mid '' isLong).ncard ≤ isLong.ncard := ncard_image_le
    have a₂ := imageBound.trans (ncard_le_card isLong)
    have ha := range_le a
    have hb := range_le b
    exact a₀.trans (by omega)
  exact ⟨⟨T, finT, subset_union_left, cardT, J, u, v, Q, pathQ, distinctEnds,
    fun j => j.rec (fun i => (endIn i).1) (fun i => midIn i.val i.property),
    tailIn, indexInj, chosenTouches, meetings, coverage, parent, ownedV, ownedE, hab, routes, literal⟩⟩

end Paper2.HighTangle
