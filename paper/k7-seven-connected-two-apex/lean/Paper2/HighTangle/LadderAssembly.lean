module

public import Paper2.HighTangle.CycleSplice

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

private def RimArc {u : V} (C : G.Walk u u) (pos : Fin 104 → ℕ) (i : Fin 104) : Set V :=
  if i.val = 103 then cycleComplementArc C (pos 0) (pos i)
  else cycleInterval C (pos i) (pos (i + 1))

private theorem rim_arc_path {u : V} {C : G.Walk u u} (hC : C.IsCycle)
    {pos : Fin 104 → ℕ} (hpos : StrictMono pos) (hlen : ∀ i, pos i < C.length) (i : Fin 104) :
    ∃ P : G.Walk (C.getVert (pos i)) (C.getVert (pos (i + 1))),
      P.IsPath ∧ walkVertices P = RimArc C pos i := by
  by_cases hi : i.val = 103
  · have hprev : (0 : Fin 104) < i := by omega
    have hend : i + 1 = 0 := by omega
    obtain ⟨P, hp, hP⟩ := (cycle_arcs C hC (hpos hprev) (hlen i)).2
    let Q := P.copy rfl (congrArg (C.getVert ∘ pos) hend.symm)
    exact ⟨Q, by simpa [Q] using hp, by simpa [Q, walkVertices, RimArc, hi] using hP⟩
  · have hnext : i < i + 1 := by omega
    simpa only [RimArc, hi, ite_false] using (cycle_arcs C hC (hpos hnext) (hlen (i + 1))).1

private theorem rim_arc_sub {u : V} {C : G.Walk u u} {pos : Fin 104 → ℕ} (i : Fin 104) :
    RimArc C pos i ⊆ walkVertices C := by
  unfold RimArc
  split <;> rintro _ ⟨k, _, rfl⟩ <;> exact C.getVert_mem_support k

private theorem rim_arc_interior {u : V} {C : G.Walk u u}
    {pos : Fin 104 → ℕ} (hlen : ∀ i, pos i < C.length) {i : Fin 104} {x : V}
    (hx : x ∈ RimArc C pos i) (hs : x ≠ C.getVert (pos i))
    (ht : x ≠ C.getVert (pos (i + 1))) :
    ∃ k < C.length, C.getVert k = x ∧
      (if i.val = 103 then k < pos 0 ∨ pos i < k else pos i < k ∧ k < pos (i + 1)) := by
  by_cases hi : i.val = 103
  · have hend : i + 1 = 0 := by omega
    simp only [RimArc, hi, ite_true] at hx ⊢
    obtain ⟨k, ⟨hk, hk'⟩, rfl⟩ := hx
    have h1 : k ≠ pos i := fun h => hs (congrArg C.getVert h)
    have h2 : k ≠ pos 0 := fun h => ht (by simpa [hend] using congrArg C.getVert h)
    exact ⟨k, hk, rfl, by omega⟩
  · simp only [RimArc, hi, ite_false] at hx ⊢
    obtain ⟨k, ⟨hlo, hhi⟩, rfl⟩ := hx
    have h1 : k ≠ pos i := fun h => hs (congrArg C.getVert h)
    have h2 : k ≠ pos (i + 1) := fun h => ht (congrArg C.getVert h)
    exact ⟨k, hhi.trans_lt (hlen _), rfl, by omega⟩

private theorem interior_rim_arc_contains_no_foot {pos : Fin 104 → ℕ} (hpos : StrictMono pos)
    {i j : Fin 104} (h : if i.val = 103 then pos j < pos 0 ∨ pos i < pos j
      else pos i < pos j ∧ pos j < pos (i + 1)) : False := by
  by_cases hi : i.val = 103
  · simp only [hi, ite_true] at h
    have hmin : (0 : Fin 104) ≤ j := by omega
    have hmax : j ≤ i := by omega
    exact h.elim (not_lt_of_ge (hpos.monotone hmin)) (not_lt_of_ge (hpos.monotone hmax))
  · simp only [hi, ite_false] at h
    have h1 := hpos.lt_iff_lt.1 h.1
    have h2 := hpos.lt_iff_lt.1 h.2
    omega

private theorem rim_arc_interiors_apart {pos : Fin 104 → ℕ} (hpos : StrictMono pos) {i j : Fin 104}
    (hne : i ≠ j) {k : ℕ}
    (hi : if i.val = 103 then k < pos 0 ∨ pos i < k else pos i < k ∧ k < pos (i + 1))
    (hj : if j.val = 103 then k < pos 0 ∨ pos j < k else pos j < k ∧ k < pos (j + 1)) : False := by
  wlog hlt : i < j generalizing i j
  · exact this hne.symm hj hi (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  have hn : i.val ≠ 103 := by omega
  simp only [hn, ite_false] at hi
  have h1 : i + 1 ≤ j := by omega
  have h2 : (0 : Fin 104) ≤ i := by omega
  have hlow := hpos.monotone h2
  have hhigh := hpos.monotone h1
  split at hj <;> omega

/-- Assemble a literal circular ladder from two disjoint cycles with the
feet in order on each rim and disjoint paths between matching feet. Each
prescribed centre is retained on the interior of its rung. -/
theorem ladder_of_ordered_rims (vertex : Fin 2 → V) (C : ∀ s, G.Walk (vertex s) (vertex s))
    (hc : ∀ s, (C s).IsCycle) (hdis : Pairwise fun s t => Disjoint (walkVertices (C s)) (walkVertices (C t)))
    (pos : Fin 2 → Fin 104 → ℕ) (ho : ∀ s, StrictMono (pos s))
    (hl : ∀ s i, pos s i < (C s).length)
    (R : ∀ i, G.Walk ((C 0).getVert (pos 0 i)) ((C 1).getVert (pos 1 i)))
    (hr : ∀ i, (R i).IsPath) (hrdis : Pairwise fun i j => Disjoint (walkVertices (R i)) (walkVertices (R j)))
    (havoid : ∀ i s, Disjoint (walkInterior (R i)) (walkVertices (C s)))
    (center : Fin 104 → V) (hcenter : ∀ i, center i ∈ walkInterior (R i)) :
    ∃ S : LadderSubdivision G, (∀ i, center i ∈ S.interior (.rung i)) ∧
      S.carrier.verts ⊆ (⋃ s, walkVertices (C s)) ∪ ⋃ i, walkVertices (R i) := by
  classical
  let foot (a : LadderVertex) := (C a.1).getVert (pos a.1 a.2)
  have finj : Function.Injective foot := by
    rintro ⟨s, i⟩ ⟨t, j⟩ h
    by_cases he : s = t
    · subst t
      exact congrArg (fun k => (s, k)) ((ho s).injective (cycle_vertex_inj (hc s) (hl s i) (hl s j) h))
    · change (C s).getVert (pos s i) = (C t).getVert (pos t j) at h
      exact (Set.disjoint_left.1 (hdis he) ((C s).getVert_mem_support (pos s i))
        (h.symm ▸ (C t).getVert_mem_support (pos t j))).elim
  let f : LadderVertex ↪ V := ⟨foot, finj⟩
  choose P hp hPV using fun s i => rim_arc_path (hc s) (ho s) (hl s) i
  let Q : ∀ e : LadderEdge, G.Walk (f e.start) (f e.finish)
    | .rim s i => P s i
    | .rung i => R i
  have hQ (e : LadderEdge) : (Q e).IsPath := by
    cases e with
    | rim s i => exact hp s i
    | rung i => exact hr i
  have on_rim (s i) : walkVertices (P s i) ⊆ walkVertices (C s) := by
    rw [hPV]
    exact rim_arc_sub i
  have rim_int {s i x} (hx : x ∈ walkInterior (P s i)) :
      ∃ k < (C s).length, (C s).getVert k = x ∧
        (if i.val = 103 then k < pos s 0 ∨ pos s i < k else pos s i < k ∧ k < pos s (i + 1)) := by
    have hm : x ∈ RimArc (C s) (pos s) i := (Set.ext_iff.1 (hPV s i) x).1 hx.1
    exact rim_arc_interior (hl s) hm (fun h => hx.2 (Or.inl h)) (fun h => hx.2 (Or.inr h))
  refine ⟨⟨f, Q, hQ, ?_, ?_⟩, (fun i => ⟨(hcenter i).1,
    fun h => (hcenter i).2 (Or.inl h), fun h => (hcenter i).2 (Or.inr h)⟩), ?_⟩
  · intro e x hx hs ht
    rintro ⟨⟨s, j⟩, rfl⟩
    cases e with
    | rung i => exact Set.disjoint_left.1 (havoid i s) ⟨hx, fun h => h.elim hs ht⟩ ((C s).getVert_mem_support _)
    | rim t i =>
      by_cases he : s = t
      · subst t
        obtain ⟨k, hk, he, hk'⟩ := rim_int (s := s) (i := i) ⟨hx, fun h => h.elim hs ht⟩
        have he' := cycle_vertex_inj (hc s) hk (hl s j) he
        exact interior_rim_arc_contains_no_foot (ho s) (he' ▸ hk')
      · exact Set.disjoint_left.1 (hdis he) ((C s).getVert_mem_support _) (on_rim t i hx)
  · intro e e' hne x hx hs ht hx' hs' ht'
    cases e with
    | rung i =>
      cases e' with
      | rung j => exact Set.disjoint_left.1 (hrdis (fun h => hne (congrArg LadderEdge.rung h))) hx hx'
      | rim s j => exact Set.disjoint_left.1 (havoid i s) ⟨hx, fun h => h.elim hs ht⟩ (on_rim s j hx')
    | rim s i =>
      cases e' with
      | rung j => exact Set.disjoint_left.1 (havoid j s) ⟨hx', fun h => h.elim hs' ht'⟩ (on_rim s i hx)
      | rim t j =>
        by_cases he : s = t
        · subst t
          obtain ⟨k, hk, he, hk'⟩ := rim_int (s := s) (i := i) ⟨hx, fun h => h.elim hs ht⟩
          obtain ⟨l, hll, he', hl'⟩ := rim_int (s := s) (i := j) ⟨hx', fun h => h.elim hs' ht'⟩
          have hkl := cycle_vertex_inj (hc s) hk hll (he.trans he'.symm)
          exact rim_arc_interiors_apart (ho s) (fun h => hne (congrArg (LadderEdge.rim s) h)) hk' (hkl.symm ▸ hl')
        · exact Set.disjoint_left.1 (hdis he) (on_rim s i hx) (on_rim t j hx')
  · intro x hx
    rw [LadderSubdivision.carrier, Subgraph.verts_iSup] at hx
    obtain ⟨e, he⟩ := mem_iUnion.1 hx
    have hx' := (Q e).mem_verts_toSubgraph.1 he
    cases e with
    | rim s i => exact Or.inl (mem_iUnion.2 ⟨s, on_rim s i hx'⟩)
    | rung i => exact Or.inr (mem_iUnion.2 ⟨i, hx'⟩)

/-- Close an arc into a ladder rim by the matching arc on the other working
cycle and the two extreme rails. The first arc keeps its vertex indices. -/
theorem close_rim_across_annulus {a b c d : V} (A : G.Walk a b) (B : G.Walk c d)
    (L : G.Walk a c) (R : G.Walk b d)
    (ha : A.IsPath) (hb : B.IsPath) (hl : L.IsPath) (hr : R.IsPath)
    (hab : Disjoint (walkVertices A) (walkVertices B))
    (hlr : Disjoint (walkVertices L) (walkVertices R))
    (hlav : Disjoint (walkInterior L) (walkVertices A ∪ walkVertices B))
    (hrav : Disjoint (walkInterior R) (walkVertices A ∪ walkVertices B)) :
    ∃ C : G.Walk a a, C.IsCycle ∧ A.length < C.length ∧
      (∀ k ≤ A.length, C.getVert k = A.getVert k) ∧
      walkVertices C = (walkVertices A ∪ walkVertices B) ∪ (walkVertices L ∪ walkVertices R) := by
  let T := R.append B.reverse
  let P := T.append L.reverse
  have end_a : a ∈ walkVertices A := A.start_mem_support
  have end_b : b ∈ walkVertices A := A.end_mem_support
  have end_c : c ∈ walkVertices B := B.start_mem_support
  have end_d : d ∈ walkVertices B := B.end_mem_support
  have hTl : walkVertices T = walkVertices R ∪ walkVertices B := by
    ext x
    exact (Walk.mem_support_append_iff _ _).trans (or_congr Iff.rfl (by simp [walkVertices]))
  have hPl : walkVertices P = (walkVertices R ∪ walkVertices B) ∪ walkVertices L := by
    ext x
    exact (Walk.mem_support_append_iff _ _).trans (or_congr (Set.ext_iff.1 hTl x) (by simp [walkVertices]))
  have hT : T.IsPath := by
    apply append_isPath hr hb.reverse
    intro x hx hy
    have hy' : x ∈ walkVertices B := by simpa only [Walk.support_reverse, List.mem_reverse, walkVertices, mem_ofPred_eq] using hy
    by_contra hne
    have hnb : x ≠ b := fun h => Set.disjoint_left.1 hab end_b (h ▸ hy')
    exact Set.disjoint_left.1 hrav ⟨hx, fun h => h.elim hnb hne⟩ (Or.inr hy')
  have hP : P.IsPath := by
    apply append_isPath hT hl.reverse
    intro x hx hy
    have hy' : x ∈ walkVertices L := by simpa only [Walk.support_reverse, List.mem_reverse, walkVertices, mem_ofPred_eq] using hy
    rcases (Set.ext_iff.1 hTl x).1 hx with hxR | hxB
    · exact (Set.disjoint_left.1 hlr hy' hxR).elim
    · by_contra hne
      have hna : x ≠ a := fun h => Set.disjoint_left.1 hab end_a (h ▸ hxB)
      exact Set.disjoint_left.1 hlav ⟨hy', fun h => h.elim hna hne⟩ (Or.inr hxB)
  have hdis : Disjoint (walkInterior A) (walkInterior P) := by
    refine Set.disjoint_left.2 fun x hx hy => ?_
    rcases (Set.ext_iff.1 hPl x).1 hy.1 with (hR | hB) | hL
    · have hnd : x ≠ d := fun h => Set.disjoint_left.1 hab (h ▸ hx.1) end_d
      exact Set.disjoint_left.1 hrav ⟨hR, fun h => h.elim (fun he => hx.2 (Or.inr he)) hnd⟩ (Or.inl hx.1)
    · exact Set.disjoint_left.1 hab hx.1 hB
    · have hnc : x ≠ c := fun h => Set.disjoint_left.1 hab (h ▸ hx.1) end_c
      exact Set.disjoint_left.1 hlav ⟨hL, fun h => h.elim (fun he => hx.2 (Or.inl he)) hnc⟩ (Or.inl hx.1)
  have hdP : d ∈ P.support := (Set.ext_iff.1 hPl d).2 (Or.inl (Or.inr end_d))
  have hlen := proper_length_of_three hdP
    (fun he => Set.disjoint_left.1 hab (he.symm ▸ end_b) end_d)
    (fun he => Set.disjoint_left.1 hab (he.symm ▸ end_a) end_d)
  refine ⟨A.append P, join_isCycle ha hP hdis (Or.inr hlen), ?_, ?_, ?_⟩
  · rw [Walk.length_append]
    omega
  · intro k hk
    simp [Walk.getVert_append', hk]
  · ext x
    rw [show walkVertices (A.append P) = walkVertices A ∪ walkVertices P from
      Set.ext (fun _ => Walk.mem_support_append_iff _ _), hPl]
    tauto_set


end Paper2.HighTangle
