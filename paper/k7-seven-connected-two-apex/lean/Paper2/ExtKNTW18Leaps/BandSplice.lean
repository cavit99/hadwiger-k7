module

public import Paper2.ExtKNTW18Leaps.ArcDepth
import GraphMinor.GM09.Section10e

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09

/-- One directed occurrence arc per vertex on a circle of `n + 1` slots. -/
structure BoundaryArcs (V : Type) (n : ℕ) where
  first : V → Fin (n + 1)
  last : V → Fin (n + 1)

namespace BoundaryArcs

variable {V E : Type} {n m : ℕ}

def slots (a : BoundaryArcs V n) (v : V) : Set (Fin (n + 1)) :=
  arcSlots (a.first v) (a.last v)

def gaps (a : BoundaryArcs V n) (v : V) : Set (Fin (n + 1)) :=
  arcGaps (a.first v) (a.last v)

def traversers (a : BoundaryArcs V n) (X : Set V) (j : Fin (n + 1)) : Set V :=
  {v ∈ X | j ∈ a.gaps v}

def CoversEdges (a : BoundaryArcs V n) (G : Graph V E) : Prop :=
  ∀ e ∈ E(G), ∃ i, ∀ v, G.Inc e v → i ∈ a.slots v

private theorem exists_reindex (a : BoundaryArcs V n)
    {f : Fin (n + 1) → Fin (m + 1)} {g : Fin (m + 1) → Fin (n + 1)}
    (hfg : GaloisConnection f g) :
    ∃ b : BoundaryArcs V m, ∀ v, f '' a.slots v ⊆ b.slots v ∧
      ∀ j ∈ b.gaps v, g j ∈ a.gaps v := by
  choose p q hp hq using fun v => reindex_arc hfg (a.first v) (a.last v)
  exact ⟨⟨p, q⟩, fun v => ⟨hp v, hq v⟩⟩

private theorem exists_merge (a b : BoundaryArcs V n) {X Y : Set V}
    (hm : ∀ v ∈ X ∩ Y, (a.slots v ∩ b.slots v).Nonempty) :
    ∃ c : BoundaryArcs V n, (∀ v ∈ X, a.slots v ⊆ c.slots v) ∧
      (∀ v ∈ Y, b.slots v ⊆ c.slots v) ∧
      ∀ j, c.traversers (X ∪ Y) j ⊆ a.traversers X j ∪ b.traversers Y j := by
  classical
  have h (v : V) :
      ∃ p q, (v ∈ X → a.slots v ⊆ arcSlots p q) ∧
        (v ∈ Y → b.slots v ⊆ arcSlots p q) ∧
        ∀ j ∈ arcGaps p q, v ∈ a.traversers X j ∪ b.traversers Y j := by
    by_cases hx : v ∈ X
    · by_cases hy : v ∈ Y
      · obtain ⟨p, q, hs, hg⟩ := merge_arcs_at_common_slot (hm v ⟨hx, hy⟩)
        refine ⟨p, q, fun _ => subset_union_left.trans hs, fun _ => subset_union_right.trans hs, ?_⟩
        intro j hj
        exact (hg hj).imp (fun h' => ⟨hx, h'⟩) (fun h' => ⟨hy, h'⟩)
      · exact ⟨a.first v, a.last v, fun _ => Subset.rfl, fun h' => (hy h').elim,
          fun _ hj => Or.inl ⟨hx, hj⟩⟩
    · by_cases hy : v ∈ Y
      · exact ⟨b.first v, b.last v, fun h' => (hx h').elim, fun _ => Subset.rfl,
          fun _ hj => Or.inr ⟨hy, hj⟩⟩
      · exact ⟨0, 0, fun h' => (hx h').elim, fun h' => (hy h').elim,
          fun j hj => (by simp [arcGaps] at hj)⟩
  choose p q hx hy hg using h
  exact ⟨⟨p, q⟩, hx, hy, fun j v hv => hg v j hv.2⟩

private theorem incidence_of_shared_edge {G A : Graph V E} (hA : A ≤ G)
    {e : E} (he : e ∈ E(A)) {v : V} (hv : G.Inc e v) : A.Inc e v := by
  obtain ⟨x, y, hxy⟩ := A.exists_isLink_of_mem_edgeSet he
  rcases (isLink_iff_inc.mp (hxy.mono hA)).2.2 v hv with rfl | rfl
  · exact hxy.inc_left
  · exact hxy.inc_right

/-- Transfer the old arcs through the ordered block map and attach a
band. Every common vertex has a slot where its reindexed old arc meets
its band arc. Charging traversed gaps accounts for both arcs at those
vertices, even when the old arc wraps around the cut. -/
theorem splice (a : BoundaryArcs V n) (band : BoundaryArcs V m)
    {G A B : Graph V E} (hA : A ≤ G) (hB : B ≤ G)
    (hG : subgraphUnion G A B = G)
    {f : Fin (n + 1) → Fin (m + 1)} {g : Fin (m + 1) → Fin (n + 1)}
    (hfg : GaloisConnection f g)
    (hcoverA : a.CoversEdges A) (hcoverB : band.CoversEdges B)
    (hcommon : ∀ v ∈ V(A) ∩ V(B), ∃ i ∈ a.slots v, f i ∈ band.slots v) :
    ∃ c : BoundaryArcs V m, c.CoversEdges G ∧
      (∀ v ∈ V(A), f '' a.slots v ⊆ c.slots v) ∧
      (∀ v ∈ V(B), band.slots v ⊆ c.slots v) ∧
      ∀ j, c.traversers V(G) j ⊆ a.traversers V(A) (g j) ∪ band.traversers V(B) j := by
  obtain ⟨a', ha'⟩ := a.exists_reindex hfg
  obtain ⟨c, hca, hcb, hcg⟩ := a'.exists_merge band (X := V(A)) (Y := V(B)) (by
    intro v hv
    obtain ⟨i, hi, hj⟩ := hcommon v hv
    exact ⟨f i, (ha' v).1 ⟨i, hi, rfl⟩, hj⟩)
  have hca' (v : V) (hv : v ∈ V(A)) : f '' a.slots v ⊆ c.slots v :=
    (ha' v).1.trans (hca v hv)
  have hV : V(A) ∪ V(B) = V(G) := by rw [← vertexSet_subgraphUnion G A B, hG]
  have hE : E(A) ∪ E(B) = E(G) := by rw [← edgeSet_subgraphUnion hA hB, hG]
  refine ⟨c, ?_, hca', hcb, ?_⟩
  · intro e he
    rcases hE.symm ▸ he with heA | heB
    · obtain ⟨i, hi⟩ := hcoverA e heA
      refine ⟨f i, fun v hv => ?_⟩
      have hvA := incidence_of_shared_edge hA heA hv
      exact hca' v hvA.vertex_mem ⟨i, hi v hvA, rfl⟩
    · obtain ⟨i, hi⟩ := hcoverB e heB
      refine ⟨i, fun v hv => ?_⟩
      have hvB := incidence_of_shared_edge hB heB hv
      exact hcb v hvB.vertex_mem (hi v hvB)
  · intro j
    rw [← hV]
    exact (hcg j).trans (union_subset_union_left _ fun v hv => ⟨hv.1, (ha' v).2 j hv.2⟩)


private theorem port_arc {p q : ℕ} (b : Fin (q + 1) → Fin (p + 1))
    (hmono : Monotone b) (hend : b (Fin.last q) = Fin.last p) (j : Fin (p + 1)) :
    ∃ a z : Fin (q + 1), a ≤ z ∧
      (∀ i, i ∈ arcSlots a z ↔ j ≤ b i ∧ ∀ k < i, b k ≤ j) ∧
      (∀ i ∈ arcGaps a z, b i = j ∧ i < Fin.last q) := by
  classical
  let L := Finset.univ.filter fun i : Fin (q + 1) => j ≤ b i
  let R := Finset.univ.filter fun i : Fin (q + 1) => ∀ k < i, b k ≤ j
  have hL : L.Nonempty := ⟨Fin.last q, by simp [L, hend, Fin.le_last]⟩
  have hR : R.Nonempty := ⟨0, by simp [R]⟩
  let a := L.min' hL
  let z := R.max' hR
  have ha : j ≤ b a := (Finset.mem_filter.mp (L.min'_mem hL)).2
  have hz : ∀ k < z, b k ≤ j := (Finset.mem_filter.mp (R.max'_mem hR)).2
  have hleft (i : Fin (q + 1)) : a ≤ i ↔ j ≤ b i :=
    ⟨fun h => ha.trans (hmono h), fun h => L.min'_le i (by simpa [L] using h)⟩
  have hright (i : Fin (q + 1)) : i ≤ z ↔ ∀ k < i, b k ≤ j :=
    ⟨fun h k hk => hz k (hk.trans_le h), fun h => R.le_max' i (by simpa [R] using h)⟩
  have hle : a ≤ z := (hright a).mpr fun k hk =>
    (lt_of_not_ge fun he => hk.not_ge ((hleft k).mpr he)).le
  refine ⟨a, z, hle, ?_, ?_⟩
  · intro i
    rw [arcSlots, ite_eq_left hle, mem_Icc, hleft, hright]
  · intro i hi
    rw [arcGaps, ite_eq_left hle] at hi
    exact ⟨le_antisymm (hz i hi.2) ((hleft i).mp hi.1), hi.2.trans_le (Fin.le_last _)⟩

private def nextSlot {m : ℕ} (i : Fin (m + 1)) : Fin (m + 1) :=
  ⟨min (i.val + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem le_nextSlot {m : ℕ} (i : Fin (m + 1)) : i ≤ nextSlot i :=
  le_min (Nat.le_succ _) (Nat.le_of_lt_succ i.isLt)

private theorem eq_of_mem_single_gap {m : ℕ} {i j : Fin (m + 1)}
    (h : i ∈ arcGaps j (nextSlot j)) : i = j ∧ i < Fin.last m := by
  rw [arcGaps, ite_eq_left (le_nextSlot j)] at h
  have h₁ : j.val ≤ i.val := h.1
  have h₂ : i.val < min (j.val + 1) m := h.2
  have h₃ := (lt_min_iff.mp h₂).1
  exact ⟨Fin.ext (by omega), (lt_min_iff.mp h₂).2⟩

/-- Schedule a band whose old and new banks run in the same direction.
The monotone frontier `b` cuts the old bank into consecutive blocks.
A band edge belongs to a slot containing its old ports, its new feet
or its interior vertices. Across each gap the only possible traversers
are the old port at the frontier and the preceding new foot. -/
theorem band_schedule {p q : ℕ} {B : Graph V E}
    (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (hs : Function.Injective s) (hr : Function.Injective r)
    (hsB : range s ⊆ V(B)) (hrB : range r ⊆ V(B))
    (b : Fin (q + 1) → Fin (p + 1)) (hb : Monotone b)
    (hend : b (Fin.last q) = Fin.last p)
    (hshared : ∀ j i, s j = r i → j ≤ b i ∧ ∀ k < i, b k ≤ j)
    (home : V → Fin (q + 1))
    (hedge : ∀ e ∈ E(B), ∃ i : Fin (q + 1), ∀ v, B.Inc e v →
      (∃ j, s j = v ∧ j ≤ b i ∧ ∀ k < i, b k ≤ j) ∨
      (∃ j, r j = v ∧ (j = i ∨ j.val + 1 = i.val)) ∨
      (v ∉ range s ∧ v ∉ range r ∧ home v = i)) :
    ∃ a : BoundaryArcs V q, a.CoversEdges B ∧
      (∀ i, i ∈ a.slots (r i)) ∧
      (∀ j i, j ≤ b i → (∀ k < i, b k ≤ j) → i ∈ a.slots (s j)) ∧
      (∀ i, a.traversers V(B) i ⊆ {s (b i), r i}) ∧
      a.traversers V(B) (Fin.last q) = ∅ := by
  classical
  choose start finish _ hslot hgap using port_arc b hb hend
  let src : V → Fin (p + 1) := Function.invFun s
  let dst : V → Fin (q + 1) := Function.invFun r
  have hsrc (j : Fin (p + 1)) : src (s j) = j := Function.leftInverse_invFun hs j
  have hdst (j : Fin (q + 1)) : dst (r j) = j := Function.leftInverse_invFun hr j
  let old : BoundaryArcs V q := ⟨start ∘ src, finish ∘ src⟩
  let newStart (v : V) := if v ∈ range r then dst v else home v
  let newLast (v : V) := if v ∈ range r then nextSlot (dst v) else home v
  let new : BoundaryArcs V q := ⟨newStart, newLast⟩
  have hslotOld (j : Fin (p + 1)) (i : Fin (q + 1)) :
      i ∈ old.slots (s j) ↔ j ≤ b i ∧ ∀ k < i, b k ≤ j := by
    simpa only [slots, old, Function.comp_apply, hsrc j] using hslot j i
  have hgapOld {j : Fin (p + 1)} {i : Fin (q + 1)} (h : i ∈ old.gaps (s j)) :
      b i = j ∧ i < Fin.last q := by
    exact hgap j i (by simpa only [gaps, old, Function.comp_apply, hsrc j] using h)
  have hnew (j : Fin (q + 1)) :
      newStart (r j) = j ∧ newLast (r j) = nextSlot j := by
    have hj : r j ∈ range r := mem_range_self j
    simp only [newStart, newLast, hj, ite_true, hdst j, and_self]
  have hnewSlot (j i : Fin (q + 1)) (h : j = i ∨ j.val + 1 = i.val) : i ∈ new.slots (r j) := by
    have he : j ≤ i ∧ i ≤ nextSlot j := by
      rcases h with rfl | h
      · exact ⟨le_rfl, le_nextSlot _⟩
      · have h₁ : j.val ≤ i.val := by omega
        have h₂ : i.val ≤ min (j.val + 1) q := le_min h.symm.le (Nat.le_of_lt_succ i.isLt)
        exact ⟨h₁, h₂⟩
    simpa only [slots, new, (hnew j).1, (hnew j).2, arcSlots, le_nextSlot, ite_true, mem_Icc] using he
  let Y := V(B) \ (range s \ range r)
  have hy (j : Fin (q + 1)) : r j ∈ Y :=
    ⟨hrB (mem_range_self j), fun h => h.2 (mem_range_self j)⟩
  have hY : range s ∪ Y = V(B) := by
    refine (union_subset hsB sdiff_subset).antisymm ?_
    intro v hv
    by_cases he : v ∈ range s
    · exact Or.inl he
    · exact Or.inr ⟨hv, fun h => he h.1⟩
  obtain ⟨a, haOld, haNew, hga⟩ := old.exists_merge new (X := range s) (Y := Y) (by
    rintro v ⟨⟨j, rfl⟩, hv⟩
    have hv' : s j ∈ range r := by_contra fun h => hv.2 ⟨mem_range_self j, h⟩
    obtain ⟨i, he⟩ := hv'
    exact ⟨i, (hslotOld j i).mpr (hshared j i he.symm), he ▸ hnewSlot i i (Or.inl rfl)⟩)
  have hload (i : Fin (q + 1)) :
      ∀ v ∈ a.traversers V(B) i, (v = s (b i) ∨ v = r i) ∧ i < Fin.last q := by
    intro v hv
    rw [← hY] at hv
    rcases hga i hv with hp | hp
    · obtain ⟨j, rfl⟩ := hp.1
      obtain ⟨he, hi⟩ := hgapOld hp.2
      exact ⟨Or.inl (congrArg s he.symm), hi⟩
    · by_cases hv : v ∈ range r
      · obtain ⟨j, rfl⟩ := hv
        have h' : i ∈ arcGaps j (nextSlot j) := by
          simpa only [gaps, new, (hnew j).1, (hnew j).2] using hp.2
        obtain ⟨rfl, hi⟩ := eq_of_mem_single_gap h'
        exact ⟨Or.inr rfl, hi⟩
      · have he := hp.2
        simp only [gaps, new, newStart, newLast, hv, ite_false, arcGaps, le_rfl, ite_true,
          mem_Ico] at he
        exact (he.2.not_ge he.1).elim
  refine ⟨a, ?_, fun i => haNew _ (hy i) (hnewSlot i i (Or.inl rfl)),
    fun j i h₁ h₂ => haOld _ (mem_range_self j) ((hslotOld j i).mpr ⟨h₁, h₂⟩),
    fun i v hv => (hload i v hv).1, ?_⟩
  · intro e he
    obtain ⟨i, hi⟩ := hedge e he
    refine ⟨i, fun v hv => ?_⟩
    rcases hi v hv with ⟨j, rfl, h⟩ | ⟨j, rfl, h⟩ | ⟨hs', hr', hh⟩
    · exact haOld _ (mem_range_self j) ((hslotOld j i).mpr h)
    · exact haNew _ (hy j) (hnewSlot j i h)
    · refine haNew v ⟨hv.vertex_mem, fun h => hs' h.1⟩ ?_
      simp only [slots, new, newStart, newLast, hr', ite_false, arcSlots, hh, le_rfl,
        ite_true, mem_Icc, and_self]
  · rw [eq_empty_iff_forall_notMem]
    exact fun v hv => (lt_irrefl _) (hload _ v hv).2

end BoundaryArcs
end Paper2.ExtKNTW18Leaps
