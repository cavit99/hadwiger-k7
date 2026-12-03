module

public import Paper2.ExtNT2016.AdjacentCrossEscape
public import Paper2.ExtNT2016.SameSegmentGeometry
public import Paper2.ExtNT2016.StarEscapeCross

/-! An adjacent cross that can reach past its star gives a free cross. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

private theorem cycleOffset_split {n : ℕ} (o q : Fin n) :
    cycleOffset o q = if q < o then n - o.val + q.val else q.val - o.val := by
  have ho := o.isLt
  have hq := q.isLt
  unfold cycleOffset
  by_cases h : q < o
  · rw [ite_eq_left h]
    change q.val < o.val at h
    exact Nat.mod_eq_of_lt (by omega)
  · rw [ite_eq_right h]
    change ¬ q.val < o.val at h
    have he : n - o.val + q.val = n + (q.val - o.val) := by omega
    rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem rotate_at_change {α : Type} [Preorder α] (q : Fin 4 → α) (second : Fin 4 → Prop)
    (same : ∀ ⦃i j⦄, i < j → (second i ↔ second j) → q i < q j)
    (below : ∀ ⦃i j⦄, i < j → second i → second j)
    (wrap : ∀ ⦃i j⦄, second i → ¬ second j → q i < q j) :
    ∃ k : Fin 4, StrictMono fun i => q (i + k) := by
  classical
  have build (k : Fin 4) (h₀ : q (0 + k) < q (1 + k)) (h₁ : q (1 + k) < q (2 + k))
      (h₂ : q (2 + k) < q (3 + k)) : StrictMono fun i => q (i + k) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  by_cases h₀ : second 0
  · have h₁ := below (show (0 : Fin 4) < 1 by decide) h₀
    have h₂ := below (show (1 : Fin 4) < 2 by decide) h₁
    have h₃ := below (show (2 : Fin 4) < 3 by decide) h₂
    exact ⟨0, build 0 (same (by decide) (iff_of_true h₀ h₁))
      (same (by decide) (iff_of_true h₁ h₂)) (same (by decide) (iff_of_true h₂ h₃))⟩
  by_cases h₁ : second 1
  · have h₂ := below (show (1 : Fin 4) < 2 by decide) h₁
    have h₃ := below (show (2 : Fin 4) < 3 by decide) h₂
    exact ⟨1, build 1 (same (by decide) (iff_of_true h₁ h₂))
      (same (by decide) (iff_of_true h₂ h₃)) (wrap h₃ h₀)⟩
  by_cases h₂ : second 2
  · have h₃ := below (show (2 : Fin 4) < 3 by decide) h₂
    exact ⟨2, build 2 (same (by decide) (iff_of_true h₂ h₃))
      (wrap h₃ h₀) (same (by decide) (iff_of_false h₀ h₁))⟩
  by_cases h₃ : second 3
  · exact ⟨3, build 3 (wrap h₃ h₀)
      (same (by decide) (iff_of_false h₀ h₁)) (same (by decide) (iff_of_false h₁ h₂))⟩
  exact ⟨0, build 0 (same (by decide) (iff_of_false h₀ h₁))
    (same (by decide) (iff_of_false h₁ h₂)) (same (by decide) (iff_of_false h₂ h₃))⟩

/-- Four vertices in cyclic order can be rotated into the order of the boundary list. -/
theorem exists_rotate_to_increasing {n : ℕ} (o : Fin n) (q : Fin 4 → Fin n)
    (h : StrictMono fun i => cycleOffset o (q i)) :
    ∃ k : Fin 4, StrictMono fun i => q (i + k) := by
  refine rotate_at_change q (fun i => q i < o) ?_ ?_ ?_
  · intro i j hij he
    have ho := h hij
    change cycleOffset o (q i) < cycleOffset o (q j) at ho
    rw [cycleOffset_split, cycleOffset_split] at ho
    change (if (q i).val < o.val then _ else _) <
      (if (q j).val < o.val then _ else _) at ho
    change ((q i).val < o.val ↔ (q j).val < o.val) at he
    change (q i).val < (q j).val
    split_ifs at ho <;> omega
  · intro i j hij hi
    have ho := h hij
    change cycleOffset o (q i) < cycleOffset o (q j) at ho
    rw [cycleOffset_split, cycleOffset_split, ite_eq_left hi] at ho
    by_contra hj
    rw [ite_eq_right hj] at ho
    have hjn := (q j).isLt
    omega
  · intro i j hi hj
    exact hi.trans_le (le_of_not_gt hj)

/-- Four increasing boundary positions can be rotated into order
starting at any given boundary position. -/
theorem exists_rotate_to_cycleOffset_increasing {n : ℕ} (o : Fin n) (q : Fin 4 → Fin n)
    (h : StrictMono q) : ∃ k : Fin 4, StrictMono fun i => cycleOffset o (q (i + k)) := by
  apply rotate_at_change (fun i => cycleOffset o (q i)) (fun i => o ≤ q i)
  · intro i j hij he
    have ho := h hij
    rw [cycleOffset_split, cycleOffset_split]
    change (if (q i).val < o.val then _ else _) < (if (q j).val < o.val then _ else _)
    change o.val ≤ (q i).val ↔ o.val ≤ (q j).val at he
    change (q i).val < (q j).val at ho
    split_ifs <;> omega
  · intro i j hij hi
    exact hi.trans (h hij).le
  · intro i j hi hj
    rw [cycleOffset_split, cycleOffset_split, ite_eq_right (not_lt.mpr hi),
      ite_eq_left (lt_of_not_ge hj)]
    have hin := (q i).isLt
    omega

def reverseAdjacentPath {x y : V} (P : OffLadderPath S x y) : OffLadderPath S y x where
  walk := P.walk.reverse
  isPath := P.isPath.reverse
  start_mem := P.end_mem
  end_mem := P.start_mem
  nontrivial := fun h => P.nontrivial (Walk.nil_reverse.mp h)
  internal_off := fun z hz hzy hzx => P.internal_off z
    (List.mem_reverse.mp (P.walk.support_reverse ▸ hz)) hzx hzy
  chord_if_short := fun h hc => P.chord_if_short (P.walk.length_reverse ▸ h) hc.symm

theorem reverseAdjacentPath_support {x y : V} (P : OffLadderPath S x y) :
    {x | x ∈ (reverseAdjacentPath P).walk.support} = {x | x ∈ P.walk.support} := by
  ext z
  change z ∈ P.walk.reverse.support ↔ z ∈ P.walk.support
  rw [Walk.support_reverse, List.mem_reverse]

/-- The two disjoint paths between opposite entries of an indexed boundary tuple. -/
structure AdjacentCrossPaths (S : LadderSubdivision G) (hubs : Fin 2 ↪ V)
    (x : Fin 4 → V) where
  first : OffLadderPath S (x 0) (x 2)
  second : OffLadderPath S (x 1) (x 3)
  disjoint : Disjoint {v | v ∈ first.walk.support} {v | v ∈ second.walk.support}
  first_off : ∀ v ∈ first.walk.support, v ∉ range hubs
  second_off : ∀ v ∈ second.walk.support, v ∉ range hubs

/-- Rotation of the four feet preserves the union of the crossing supports. -/
theorem rotate_cross_paths {x : Fin 4 → V}
    (A : AdjacentCrossPaths S hubs x) (k : Fin 4) :
    ∃ A' : AdjacentCrossPaths S hubs (fun j => x (j + k)),
      ({v | v ∈ A'.first.walk.support} ∪ {v | v ∈ A'.second.walk.support}) =
        {v | v ∈ A.first.walk.support} ∪ {v | v ∈ A.second.walk.support} := by
  have hP := reverseAdjacentPath_support A.first
  have hQ := reverseAdjacentPath_support A.second
  have hPZ : ∀ v ∈ (reverseAdjacentPath A.first).walk.support, v ∉ range hubs :=
    fun v hv => A.first_off v ((Set.ext_iff.mp hP v).mp hv)
  have hQZ : ∀ v ∈ (reverseAdjacentPath A.second).walk.support, v ∉ range hubs :=
    fun v hv => A.second_off v ((Set.ext_iff.mp hQ v).mp hv)
  fin_cases k
  · exact ⟨⟨A.first, A.second, A.disjoint, A.first_off, A.second_off⟩, rfl⟩
  · refine ⟨⟨A.second, reverseAdjacentPath A.first, hP.symm ▸ A.disjoint.symm, A.second_off, hPZ⟩, ?_⟩
    change {v | v ∈ A.second.walk.support} ∪ {v | v ∈ (reverseAdjacentPath A.first).walk.support} = _
    rw [hP, union_comm]
  · exact ⟨⟨reverseAdjacentPath A.first, reverseAdjacentPath A.second,
      hP.symm ▸ hQ.symm ▸ A.disjoint, hPZ, hQZ⟩, congrArg₂ (· ∪ ·) hP hQ⟩
  · refine ⟨⟨reverseAdjacentPath A.second, A.first, hQ.symm ▸ A.disjoint.symm, hQZ, A.first_off⟩, ?_⟩
    change {v | v ∈ (reverseAdjacentPath A.second).walk.support} ∪ {v | v ∈ A.first.walk.support} = _
    rw [hQ, union_comm]

theorem cell_adjacent_incident (c : Fin 104) (j : Fin 4) :
    ∃ z, (cellStep c j).1.incidentTo z ∧ (cellStep c (j + 1)).1.incidentTo z := by
  have first (d : DirectedSegment) : d.1.incidentTo d.finish := by
    obtain ⟨e, r⟩ := d
    cases r
    · exact Or.inr rfl
    · exact Or.inl rfl
  have second (d : DirectedSegment) : d.1.incidentTo d.start := by
    obtain ⟨e, r⟩ := d
    cases r
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h := first (cellStep c j)
  rw [cellStep_finish c j] at h
  exact ⟨_, h, second _⟩

/-- The free-cross lift accepts feet given from any starting index of
the cyclic boundary order. -/
theorem hasK7Minor_of_cyclic_free_cross_at_star (v : LadderVertex)
    (B : RetainedVanes S hubs (nonincidentMarks v)) {F : LadderFace}
    (hv : S.vertex v ∈ F.boundary S)
    (o : Fin (F.boundaryList S).length) (q : Fin 4 → Fin (F.boundaryList S).length)
    (hq : StrictMono fun i => cycleOffset o (q i))
    (P : OffLadderPath S ((F.boundaryList S).get (q 0)) ((F.boundaryList S).get (q 2)))
    (Q : OffLadderPath S ((F.boundaryList S).get (q 1)) ((F.boundaryList S).get (q 3)))
    (hPQ : Disjoint {x | x ∈ P.walk.support} {x | x ∈ Q.walk.support})
    (hPZ : ∀ x ∈ P.walk.support, x ∉ range hubs) (hQZ : ∀ x ∈ Q.walk.support, x ∉ range hubs)
    (hsep : ∀ e (i : Fin 4), ¬ ((F.boundaryList S).get (q i) ∈ segmentVerts S e ∧
      (F.boundaryList S).get (q (i + 2)) ∈ segmentVerts S e))
    (hcover : ∀ e f, (∃ z, e.incidentTo z ∧ f.incidentTo z) →
      ¬ ∀ i, (F.boundaryList S).get (q i) ∈ segmentVerts S e ∪ segmentVerts S f) :
    HasK7Minor G := by
  obtain ⟨k, hk⟩ := exists_rotate_to_increasing o q hq
  obtain ⟨A, _⟩ := rotate_cross_paths (S := S) (hubs := hubs)
    (x := fun i => (F.boundaryList S).get (q i)) ⟨P, Q, hPQ, hPZ, hQZ⟩ k
  let X : LadderCross S F := ⟨_, hk, A.first, A.second, A.disjoint⟩
  have hsep' (e : LadderEdge) (i : Fin 4) :
      ¬ ((F.boundaryList S).get (X.q i) ∈ segmentVerts S e ∧
        (F.boundaryList S).get (X.q (i + 2)) ∈ segmentVerts S e) := by
    change ¬ ((F.boundaryList S).get (q (i + k)) ∈ segmentVerts S e ∧
      (F.boundaryList S).get (q (i + 2 + k)) ∈ segmentVerts S e)
    simpa only [add_assoc, add_comm (2 : Fin 4) k] using hsep e (i + k)
  have hcover' (e f : LadderEdge) (hMeet : ∃ z, e.incidentTo z ∧ f.incidentTo z) :
      ¬ ∀ i, (F.boundaryList S).get (X.q i) ∈ segmentVerts S e ∪ segmentVerts S f := by
    intro h
    apply hcover e f hMeet
    intro i
    have hi := h (i - k)
    change (F.boundaryList S).get (q (i - k + k)) ∈ segmentVerts S e ∪ segmentVerts S f at hi
    rwa [sub_add_cancel] at hi
  apply hasK7Minor_of_free_cross_at_retained_star v B hv X ?_ A.first_off A.second_off
  cases F with
  | cell c =>
    exact ⟨fun j i _ => hsep' (cellStep c j).1 i,
      fun j => hcover' (cellStep c j).1 (cellStep c (j + 1)).1 (cell_adjacent_incident c j)⟩
  | rim s =>
    exact ⟨fun j i _ => hsep' (.rim s j) i,
      fun j => hcover' (.rim s j) (.rim s (j + 1)) ⟨_, Or.inr rfl, Or.inl rfl⟩⟩

/-- A path between two legs and an escaping path from the star give
a free cross whenever their four feet alternate. -/
theorem hasK7Minor_of_cyclic_escape_pair (v : LadderVertex)
    (B : RetainedVanes S hubs (nonincidentMarks v)) {F : LadderFace}
    (hv : S.vertex v ∈ F.boundary S)
    (o : Fin (F.boundaryList S).length) (q : Fin 4 → Fin (F.boundaryList S).length)
    (hq : StrictMono fun i => cycleOffset o (q i))
    (P : OffLadderPath S ((F.boundaryList S).get (q 0)) ((F.boundaryList S).get (q 2)))
    (Q : OffLadderPath S ((F.boundaryList S).get (q 1)) ((F.boundaryList S).get (q 3)))
    (hPQ : Disjoint {x | x ∈ P.walk.support} {x | x ∈ Q.walk.support})
    (hPZ : ∀ x ∈ P.walk.support, x ∉ range hubs) (hQZ : ∀ x ∈ Q.walk.support, x ∉ range hubs)
    {e f : LadderEdge} (he : e.incidentTo v) (hf : f.incidentTo v) (hef : e ≠ f)
    (ha : (F.boundaryList S).get (q 0) ∈ segmentVerts S e)
    (hb : (F.boundaryList S).get (q 2) ∈ segmentVerts S f)
    (ha' : (F.boundaryList S).get (q 0) ≠ S.vertex v)
    (hb' : (F.boundaryList S).get (q 2) ≠ S.vertex v)
    (hx : (F.boundaryList S).get (q 1) = S.vertex v ∨
      (F.boundaryList S).get (q 1) ∈ S.interior e ∨ (F.boundaryList S).get (q 1) ∈ S.interior f)
    (hy : (F.boundaryList S).get (q 3) ∉ starVertices S v) : HasK7Minor G := by
  obtain ⟨hs₀, hs₁, hcover⟩ := escape_feet_are_free S he hf hef ha hb ha' hb'
    hx (fun g hg hy' => hy ⟨g, hg, hy'⟩)
  apply hasK7Minor_of_cyclic_free_cross_at_star v B hv o q hq P Q hPQ hPZ hQZ
  · intro g i
    fin_cases i
    · exact hs₀ g
    · exact hs₁ g
    · exact fun h => hs₀ g ⟨h.2, h.1⟩
    · exact fun h => hs₁ g ⟨h.2, h.1⟩
  · intro g j hj hall
    apply hcover g j hj
    intro t ht
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hall 0
    · exact hall 2
    · exact hall 1
    · exact hall 3

/-- An exterior attachment beyond the two consecutive segments turns a
cross on those segments into a free cross on the original face. -/
theorem hasK7Minor_of_adjacent_cross_exterior_attachment (v : LadderVertex)
    (B : RetainedVanes S hubs (nonincidentMarks v)) {F : LadderFace}
    (hv : S.vertex v ∈ F.boundary S)
    (o : Fin (F.boundaryList S).length) (q : Fin 5 → Fin (F.boundaryList S).length)
    (hq : StrictMono fun i => cycleOffset o (q i))
    (P : OffLadderPath S ((F.boundaryList S).get (q 2)) ((F.boundaryList S).get (q 0)))
    (Q : OffLadderPath S ((F.boundaryList S).get (q 1)) ((F.boundaryList S).get (q 3)))
    (hPQ : Disjoint {x | x ∈ P.walk.support} {x | x ∈ Q.walk.support})
    (hPZ : ∀ x ∈ P.walk.support, x ∉ range hubs) (hQZ : ∀ x ∈ Q.walk.support, x ∉ range hubs)
    {e f : LadderEdge} (he : e.incidentTo v) (hf : f.incidentTo v) (hef : e ≠ f)
    (ha : (F.boundaryList S).get (q 0) ∈ segmentVerts S e)
    (hb : (F.boundaryList S).get (q 1) ∈ S.interior e)
    (hc : (F.boundaryList S).get (q 2) ∈ S.interior f)
    (hd : (F.boundaryList S).get (q 3) ∈ segmentVerts S f)
    (ha' : (F.boundaryList S).get (q 0) ≠ S.vertex v)
    (hd' : (F.boundaryList S).get (q 3) ≠ S.vertex v)
    (hy : (F.boundaryList S).get (q 4) ∉ starVertices S v)
    (D : Set V) (hD : D ⊆ (S.carrier.verts ∪ range hubs)ᶜ)
    (hconn : (G.induce D).Connected)
    (hattach : ∃ x ∈ D, G.Adj ((F.boundaryList S).get (q 4)) x)
    (hcontact : ∃ z ∈ D, z ∈ P.walk.support ∨ z ∈ Q.walk.support) : HasK7Minor G := by
  let x (i : Fin 5) := (F.boundaryList S).get (q i)
  have hyS : x 4 ∈ S.carrier.verts :=
    F.boundary_subset S ((F.mem_boundaryList S _).mp (List.get_mem _ (q 4)))
  have hyZ : x 4 ∉ range hubs := fun h => Set.disjoint_left.mp B.outside h hyS
  have hy_ne {i : Fin 5} (hi : x i ∈ starVertices S v) : x 4 ≠ x i := by
    intro h
    apply hy
    change x 4 ∈ starVertices S v
    rwa [h]
  have hb' : x 1 ≠ S.vertex v := by
    rcases he with h | h
    · exact fun hh => hb.2.1 (hh.trans (congrArg S.vertex h))
    · exact fun hh => hb.2.2 (hh.trans (congrArg S.vertex h))
  have hc' : x 2 ≠ S.vertex v := by
    rcases hf with h | h
    · exact fun hh => hc.2.1 (hh.trans (congrArg S.vertex h))
    · exact fun hh => hc.2.2 (hh.trans (congrArg S.vertex h))
  have hyoff : x 4 ∉ P.walk.support ∧ x 4 ∉ Q.walk.support := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact P.internal_off _ h (hy_ne ⟨f, hf, hc.1⟩) (hy_ne ⟨e, he, ha⟩) hyS
    · exact Q.internal_off _ h (hy_ne ⟨e, he, hb.1⟩) (hy_ne ⟨f, hf, hd⟩) hyS
  rcases exists_adjacent_cross_extension P Q hPQ hPZ hQZ hyS hyZ hD hconn hattach hcontact hyoff with
    ⟨L, hL, hLZ⟩ | ⟨L, hL, hLZ⟩
  · let k : Fin 4 → Fin 5 := ![1, 2, 3, 4]
    have hk : StrictMono k := by decide
    exact hasK7Minor_of_cyclic_escape_pair v B hv o (q ∘ k) (hq.comp hk) Q L hL.symm hQZ hLZ
      he hf hef hb.1 hd hb' hd' (Or.inr (Or.inr hc)) hy
  · let k : Fin 4 → Fin 5 := ![0, 1, 2, 4]
    have hk : StrictMono k := by decide
    have hR := reverseAdjacentPath_support P
    have hRZ : ∀ z ∈ (reverseAdjacentPath P).walk.support, z ∉ range hubs :=
      fun z hz => hPZ z ((Set.ext_iff.mp hR z).mp hz)
    exact hasK7Minor_of_cyclic_escape_pair v B hv o (q ∘ k) (hq.comp hk) (reverseAdjacentPath P) L
      (hR.symm ▸ hL.symm) hRZ hLZ he hf hef ha hc.1 ha' hc' (Or.inr (Or.inl hb)) hy

end Paper2.ExtNT2016
