module

public import Paper2.ExtNT2016.FaceBoundaries

/-! The cyclic boundary edges of the subdivided ladder. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

private theorem oriented_segment (S : LadderSubdivision G) (d : DirectedSegment) {a b : LadderVertex}
    (ha : d.start = a) (hb : d.finish = b) :
    ∃ W : G.Walk (S.vertex a) (S.vertex b),
      W.support = stepPrefix S d ++ [S.vertex b] ∧ W.toSubgraph = (S.path d.1).toSubgraph := by
  subst a b
  refine ⟨directedPath S d, ?_, ?_⟩
  · exact ((directedPath S d).support_dropLast_concat (directedPath_nonnil S d)).symm
  · obtain ⟨e, b⟩ := d
    cases b
    · rfl
    · exact (S.path e).toSubgraph_reverse

private theorem consecutive_segments (S : LadderSubdivision G) (v : ℕ → LadderVertex)
    (d : ℕ → DirectedSegment) (ha : ∀ j, (d j).start = v j) (hb : ∀ j, (d j).finish = v (j + 1))
    (n : ℕ) :
    ∃ W : G.Walk (S.vertex (v 0)) (S.vertex (v n)),
      W.support = (List.ofFn (fun j : Fin n => d j.val)).flatMap (stepPrefix S) ++ [S.vertex (v n)] ∧
      ∀ x y, W.toSubgraph.Adj x y ↔ ∃ j : Fin n, (S.path (d j.val).1).toSubgraph.Adj x y := by
  induction n with
  | zero => exact ⟨.nil, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨P, hP, heP⟩ := ih
    obtain ⟨Q, hQ, heQ⟩ := oriented_segment S (d n) (ha n) (hb n)
    refine ⟨P.append Q, ?_, ?_⟩
    · rw [List.ofFn_succ_last, List.flatMap_append, List.flatMap_singleton,
        Walk.support_append_eq_support_dropLast_append, hP, List.dropLast_concat,
        hQ, List.append_assoc]
      simp only [Fin.val_castSucc, Fin.val_last]
    · intro x y
      simp only [Walk.toSubgraph_append, Subgraph.sup_adj, heP, heQ, Fin.exists_fin_succ',
        Fin.val_castSucc, Fin.val_last]

/-- The boundary list is the circuit through exactly the subdivided
segments of its face. The edge statement records both inclusions. -/
theorem LadderFace.exists_boundary_walk (F : LadderFace) (S : LadderSubdivision G) :
    ∃ u : V, ∃ W : G.Walk u u,
      W.support = F.boundaryList S ++ [u] ∧
      ∀ x y, W.toSubgraph.Adj x y ↔ ∃ e, F.uses e ∧ (S.path e).toSubgraph.Adj x y := by
  cases F with
  | rim s =>
    let v (j : ℕ) : LadderVertex := (s, Fin.ofNat 104 j)
    let d (j : ℕ) : DirectedSegment := (.rim s (Fin.ofNat 104 j), false)
    have hnat (j : Fin 104) : Fin.ofNat 104 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    obtain ⟨W, hW, heW⟩ := consecutive_segments S v d (fun _ => rfl)
      (by
        intro j
        exact congrArg (Prod.mk s) (Fin.ofNat_add j (1 : Fin 104))) 104
    have hsteps : (LadderFace.rim s).steps = List.ofFn (fun j : Fin 104 => d j.val) := by
      apply congrArg List.ofFn
      funext j
      simp only [d, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
    refine ⟨S.vertex (s, 0), W, ?_, ?_⟩
    · rw [LadderFace.boundaryList_eq, hsteps]
      exact hW
    · intro x y
      rw [heW]
      constructor
      · rintro ⟨j, hj⟩
        change (S.path (.rim s (Fin.ofNat 104 j.val))).toSubgraph.Adj x y at hj
        rw [hnat j] at hj
        exact ⟨.rim s j, rfl, hj⟩
      · rintro ⟨e, he, hj⟩
        rcases (uses_iff_step (.rim s) e).mp he with ⟨t, ht, rfl⟩
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (show t ∈ List.ofFn _ from ht)
        refine ⟨j, ?_⟩
        change (S.path (.rim s (Fin.ofNat 104 j.val))).toSubgraph.Adj x y
        rwa [hnat j]
  | cell i =>
    let v (j : ℕ) := cellCorner i (Fin.ofNat 4 j)
    let d (j : ℕ) := cellStep i (Fin.ofNat 4 j)
    obtain ⟨W, hW, heW⟩ := consecutive_segments S v d (fun _ => rfl)
      (by
        intro j
        exact (cellStep_finish i _).trans (congrArg (cellCorner i) (Fin.ofNat_add j (1 : Fin 4)))) 4
    have hsteps : (LadderFace.cell i).steps = List.ofFn (fun j : Fin 4 => d j.val) := by
      have he : (fun j : Fin 4 => d j.val) = cellStep i := by
        funext j
        simp only [d, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
      rw [he]
      rfl
    refine ⟨S.vertex (v 0), W, ?_, ?_⟩
    · rw [LadderFace.boundaryList_eq, hsteps]
      exact hW
    · intro x y
      rw [heW]
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨(d j.val).1, (uses_iff_step _ _).mpr ⟨_, hsteps.symm ▸ List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩, hj⟩
      · rintro ⟨e, he, hj⟩
        obtain ⟨t, ht, rfl⟩ := (uses_iff_step _ e).mp he
        rw [hsteps] at ht
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
        exact ⟨j, hj⟩

/-- The ladder's face edges are exactly those joining consecutive
entries of the boundary list in cyclic order. -/
theorem LadderFace.boundary_edges_iff (F : LadderFace) (S : LadderSubdivision G) (x y : V) :
    (∃ e, F.uses e ∧ (S.path e).toSubgraph.Adj x y) ↔
      ∃ a : Fin (F.boundaryList S).length,
        let b : Fin (F.boundaryList S).length := ⟨(a.val + 1) % (F.boundaryList S).length,
          Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt a.isLt)⟩
        (x = (F.boundaryList S).get a ∧ y = (F.boundaryList S).get b) ∨
          (y = (F.boundaryList S).get a ∧ x = (F.boundaryList S).get b) := by
  obtain ⟨u, W, hW, hE⟩ := F.exists_boundary_walk S
  have hlen : W.length = (F.boundaryList S).length := by
    have he := congrArg List.length hW
    simp only [Walk.length_support, List.length_append, List.length_singleton] at he
    omega
  have hvert (a : Fin (F.boundaryList S).length) : W.getVert a.val = (F.boundaryList S).get a := by
    apply Option.some.inj
    rw [W.getVert_eq_support_getElem? (by rw [hlen]; exact a.isLt.le), hW,
      List.getElem?_append_left a.isLt, List.getElem?_eq_getElem a.isLt]
    rfl
  have hsuc (a : Fin (F.boundaryList S).length) :
      W.getVert (a.val + 1) = (F.boundaryList S).get ⟨(a.val + 1) % (F.boundaryList S).length,
        Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt a.isLt)⟩ := by
    rw [← hvert]
    change W.getVert (a.val + 1) = W.getVert ((a.val + 1) % (F.boundaryList S).length)
    by_cases h : a.val + 1 < (F.boundaryList S).length
    · rw [Nat.mod_eq_of_lt h]
    · have he : a.val + 1 = (F.boundaryList S).length := by have := a.isLt; omega
      simp [he, ← hlen]
  rw [← hE, W.toSubgraph_adj_iff]
  constructor
  · rintro ⟨k, hk, hlt⟩
    let a : Fin (F.boundaryList S).length := ⟨k, hlen ▸ hlt⟩
    refine ⟨a, ?_⟩
    have h₁ := hvert a
    have h₂ := hsuc a
    rcases Sym2.eq_iff.mp hk with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact Or.inl ⟨hx.symm.trans h₁, hy.symm.trans h₂⟩
    · exact Or.inr ⟨hy.symm.trans h₁, hx.symm.trans h₂⟩
  · rintro ⟨a, h⟩
    refine ⟨a.val, Sym2.eq_iff.mpr ?_, hlen.symm ▸ a.isLt⟩
    rw [hvert a, hsuc a]
    exact h.imp (fun ⟨hx, hy⟩ => ⟨hx.symm, hy.symm⟩) (fun ⟨hy, hx⟩ => ⟨hy.symm, hx.symm⟩)

theorem LadderFace.boundary_consecutive_adj (F : LadderFace) (S : LadderSubdivision G)
    (a : Fin (F.boundaryList S).length) :
    let b : Fin (F.boundaryList S).length := ⟨(a.val + 1) % (F.boundaryList S).length,
      Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt a.isLt)⟩
    ∃ e, F.uses e ∧ (S.path e).toSubgraph.Adj ((F.boundaryList S).get a) ((F.boundaryList S).get b) :=
  (F.boundary_edges_iff S _ _).mpr ⟨a, Or.inl ⟨rfl, rfl⟩⟩

end Paper2.ExtNT2016
