module

public import Paper2.ExtNT2016.BoundaryWalk
public import Paper2.ExtNT2016.Rigidity

/-! A segment of a ladder face is a closed interval of its actual
cyclic boundary, including when the segment crosses the list seam. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

/-- Advance by a specified number of boundary edges. -/
def cycleAdvance {n : ℕ} (o : Fin n) (j : ℕ) : Fin n :=
  ⟨(o.val + j) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt o.isLt)⟩

/-- The forward distance between two indices of a cyclic order. -/
def cycleOffset {n : ℕ} (o q : Fin n) : ℕ := (n - o.val + q.val) % n

theorem cycleOffset_lt {n : ℕ} (o q : Fin n) : cycleOffset o q < n :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt o.isLt)

theorem cycleAdvance_offset {n : ℕ} (o q : Fin n) : cycleAdvance o (cycleOffset o q) = q := by
  apply Fin.ext
  simp only [cycleAdvance, cycleOffset]
  rw [Nat.add_mod_mod, ← add_assoc, Nat.add_sub_of_le o.isLt.le, Nat.add_mod_left,
    Nat.mod_eq_of_lt q.isLt]

theorem cycleOffset_advance {n : ℕ} (o : Fin n) {j : ℕ} (hj : j < n) :
    cycleOffset o (cycleAdvance o j) = j := by
  simp only [cycleAdvance, cycleOffset]
  rw [Nat.add_mod_mod, ← add_assoc, Nat.sub_add_cancel o.isLt.le, Nat.add_mod_left, Nat.mod_eq_of_lt hj]

theorem cycleAdvance_add {n : ℕ} (o : Fin n) (i j : ℕ) :
    cycleAdvance (cycleAdvance o i) j = cycleAdvance o (i + j) := by
  apply Fin.ext
  simp only [cycleAdvance, Nat.mod_add_mod, add_assoc]

theorem cycleAdvance_zero {n : ℕ} (o : Fin n) : cycleAdvance o 0 = o := by
  apply Fin.ext
  simp [cycleAdvance, Nat.mod_eq_of_lt o.isLt]

private theorem cycleAdvance_length {n : ℕ} (o : Fin n) : cycleAdvance o n = o := by
  apply Fin.ext
  simp [cycleAdvance, Nat.mod_eq_of_lt o.isLt]

private theorem directed_mem_segment {S : LadderSubdivision G} {e : LadderEdge}
    (rev : Bool) {x : V} : x ∈ (directedPath S (e, rev)).support ↔ x ∈ segmentVerts S e := by
  cases rev with
  | false => exact Iff.rfl
  | true =>
    change x ∈ (S.path e).reverse.support ↔ x ∈ (S.path e).support
    rw [Walk.support_reverse, List.mem_reverse]

private theorem face_uses_edge_of_endpoints (S : LadderSubdivision G) (F : LadderFace) (e : LadderEdge)
    (h₀ : S.vertex e.start ∈ F.boundary S) (h₁ : S.vertex e.finish ∈ F.boundary S) : F.uses e := by
  cases F with
  | rim t =>
    cases e with
    | rim s i => exact (rim_face_at_branch S s t i).mp h₀
    | rung i =>
      have he₀ : t = 0 := (rim_face_at_branch S 0 t i).mp h₀
      have he₁ : t = 1 := (rim_face_at_branch S 1 t i).mp h₁
      exact (show (0 : Fin 2) ≠ 1 by decide) (he₀.symm.trans he₁)
  | cell j =>
    cases e with
    | rung i => exact (cell_face_at_branch S 0 j i).mp h₀
    | rim s i =>
      change j = i
      rcases (cell_face_at_branch S s j i).mp h₀ with h | h
      · exact h.symm
      · rcases (cell_face_at_branch S s j (i + 1)).mp h₁ with h' | h'
        · have he : (j + 1) + 1 = j := h ▸ h'
          have hv := congrArg Fin.val he
          simp only [Fin.val_add, Fin.val_one] at hv
          have := j.isLt
          omega
        · exact (add_right_cancel h').symm

/-- Two distinct feet of a face on one segment determine a segment
used by that face, even if both feet are branch vertices. -/
theorem face_uses_edge_of_two_feet (S : LadderSubdivision G) (F : LadderFace) (e : LadderEdge)
    {x y : V} (hxy : x ≠ y) (hx : x ∈ F.boundary S) (hy : y ∈ F.boundary S)
    (hxE : x ∈ segmentVerts S e) (hyE : y ∈ segmentVerts S e) : F.uses e := by
  classical
  have ends (z : V) (hz : z ∈ segmentVerts S e) :
      z ∈ S.interior e ∨ z = S.vertex e.start ∨ z = S.vertex e.finish := by
    by_cases h₀ : z = S.vertex e.start
    · exact Or.inr (Or.inl h₀)
    · by_cases h₁ : z = S.vertex e.finish
      · exact Or.inr (Or.inr h₁)
      · exact Or.inl ⟨hz, h₀, h₁⟩
  rcases ends x hxE with h | rfl | rfl
  · exact (face_at_interior S h F).mp hx
  · rcases ends y hyE with h | rfl | rfl
    · exact (face_at_interior S h F).mp hy
    · exact (hxy rfl).elim
    · exact face_uses_edge_of_endpoints S F e hx hy
  · rcases ends y hyE with h | rfl | rfl
    · exact (face_at_interior S h F).mp hy
    · exact face_uses_edge_of_endpoints S F e hy hx
    · exact (hxy rfl).elim

private theorem cycle_direction {n m : ℕ} [NeZero n] (q : ℕ → Fin n)
    (hstep : ∀ j < m, q (j + 1) = q j + 1 ∨ q j = q (j + 1) + 1)
    (hinj : ∀ i j, i ≤ m → j ≤ m → q i = q j → i = j) :
    (∀ j ≤ m, q j = q 0 + Fin.ofNat n j) ∨
      (∀ j ≤ m, q j = q 0 - Fin.ofNat n j) := by
  have hcast (j : ℕ) : Fin.ofNat n (j + 1) = Fin.ofNat n j + 1 := by
    apply Fin.ext
    simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod]
  by_cases hm : m = 0
  · left
    intro j hj
    have h : j = 0 := by omega
    simp [h]
  rcases hstep 0 (Nat.pos_of_ne_zero hm) with hf | hb
  · left
    have h (i : ℕ) (hi : i < m) : q (i + 1) = q i + 1 := by
      induction i with
      | zero => exact hf
      | succ i ih =>
        rcases hstep (i + 1) hi with he | he
        · exact he
        · have hp := ih (by omega)
          have heq : q i = q (i + 1 + 1) := add_right_cancel (hp.symm.trans he)
          have := hinj i (i + 1 + 1) (by omega) (by omega) heq
          omega
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [h j (by omega), ih (by omega), add_assoc]
      exact congrArg (q 0 + ·) (hcast j).symm
  · right
    have h (i : ℕ) (hi : i < m) : q i = q (i + 1) + 1 := by
      induction i with
      | zero => exact hb
      | succ i ih =>
        rcases hstep (i + 1) hi with he | he
        · have hp := ih (by omega)
          have := hinj i (i + 1 + 1) (by omega) (by omega) (hp.trans he.symm)
          omega
        · exact he
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have he : q (j + 1) = q j - 1 := eq_sub_of_add_eq (h j (by omega)).symm
      rw [he, ih (by omega), sub_sub]
      exact congrArg (q 0 - ·) (hcast j).symm

/-- The face support of a segment is represented by its directed
replacement path advancing from one index of the boundary list. -/
theorem exists_face_directed_interval (S : LadderSubdivision G) (F : LadderFace) (e : LadderEdge)
    (he : F.uses e) :
    ∃ (rev : Bool) (o : Fin (F.boundaryList S).length),
      (directedPath S (e, rev)).length < (F.boundaryList S).length ∧
        ∀ j ≤ (directedPath S (e, rev)).length,
          (F.boundaryList S).get (cycleAdvance o j) = (directedPath S (e, rev)).getVert j := by
  classical
  let L := F.boundaryList S
  let n := L.length
  let p := S.path e
  have hn : 4 ≤ n := F.boundaryList_length S
  let : NeZero n := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 4) hn)⟩
  have hget : Function.Injective L.get := List.nodup_iff_injective_get.mp (F.boundaryList_nodup S)
  have hv (j : ℕ) : p.getVert j ∈ L := (F.mem_boundaryList S _).mpr ⟨e, he, p.getVert_mem_support j⟩
  let q (j : ℕ) : Fin n := Classical.choose (List.mem_iff_get.mp (hv j))
  have hq (j : ℕ) : L.get (q j) = p.getVert j := Classical.choose_spec (List.mem_iff_get.mp (hv j))
  have hinj (i j : ℕ) (hi : i ≤ p.length) (hj : j ≤ p.length) (h : q i = q j) : i = j :=
    (S.isPath e).getVert_injOn hi hj ((hq i).symm.trans ((congrArg L.get h).trans (hq j)))
  have hbound : p.length < n := by
    have hcard : n ≥ p.length + 1 := by
      let f : Fin (p.length + 1) → Fin n := fun j => q j.val
      have hf : Function.Injective f := fun i j h =>
        Fin.ext (hinj i.val j.val (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) h)
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    omega
  have hs (j : ℕ) (hj : j < p.length) : q (j + 1) = q j + 1 ∨ q j = q (j + 1) + 1 := by
    obtain ⟨i, hh⟩ := (F.boundary_edges_iff S _ _).mp ⟨e, he, p.toSubgraph_adj_getVert hj⟩
    have hi : cycleAdvance i 1 = i + 1 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
      rfl
    change (p.getVert j = L.get i ∧ p.getVert (j + 1) = L.get (cycleAdvance i 1)) ∨
      (p.getVert (j + 1) = L.get i ∧ p.getVert j = L.get (cycleAdvance i 1)) at hh
    rcases hh with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
    · have he₀ := hget ((hq j).trans h₀)
      have he₁ := hget ((hq (j + 1)).trans h₁)
      exact Or.inl (he₁.trans (hi.trans (congrArg (· + 1) he₀.symm)))
    · have he₀ := hget ((hq j).trans h₀)
      have he₁ := hget ((hq (j + 1)).trans h₁)
      exact Or.inr (he₀.trans (hi.trans (congrArg (· + 1) he₁.symm)))
  have hadd (o : Fin n) (j : ℕ) : cycleAdvance o j = o + Fin.ofNat n j := by
    apply Fin.ext
    simp only [cycleAdvance, Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]
  rcases cycle_direction q hs hinj with hf | hb
  · refine ⟨false, q 0, hbound, fun j hj => ?_⟩
    rw [hadd, ← hf j hj]
    exact hq j
  · refine ⟨true, q p.length, ?_, ?_⟩
    · change p.reverse.length < n
      rwa [Walk.length_reverse]
    intro j hj
    change j ≤ p.reverse.length at hj
    rw [Walk.length_reverse] at hj
    change L.get (cycleAdvance (q p.length) j) = p.reverse.getVert j
    rw [Walk.getVert_reverse, ← hq (p.length - j), hadd, hb p.length le_rfl,
      hb (p.length - j) (Nat.sub_le ..)]
    congr 1
    have heq : Fin.ofNat n (p.length - j) + Fin.ofNat n j = Fin.ofNat n p.length := by
      have he := Fin.ofNat_add (p.length - j) (Fin.ofNat n j)
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (hj.trans_lt hbound), Nat.sub_add_cancel hj] at he
      exact he
    rw [← heq]
    abel

/-- An index belongs to the closed segment exactly up to the segment
length, measured from the initial vertex in the cyclic order. -/
theorem exists_face_segment_interval (S : LadderSubdivision G) (F : LadderFace) (e : LadderEdge)
    (he : F.uses e) :
    ∃ (rev : Bool) (o : Fin (F.boundaryList S).length),
      let p := directedPath S (e, rev)
      p.length < (F.boundaryList S).length ∧
      (∀ j ≤ p.length, (F.boundaryList S).get (cycleAdvance o j) = p.getVert j) ∧
      ∀ q, (F.boundaryList S).get q ∈ segmentVerts S e ↔ cycleOffset o q ≤ p.length := by
  obtain ⟨rev, o, hlen, hget⟩ := exists_face_directed_interval S F e he
  let p := directedPath S (e, rev)
  have hs {x : V} : x ∈ p.support ↔ x ∈ segmentVerts S e := directed_mem_segment rev
  refine ⟨rev, o, hlen, hget, fun q => ⟨?_, ?_⟩⟩
  · intro hq
    obtain ⟨j, hj, hjl⟩ := Walk.mem_support_iff_exists_getVert.mp (hs.mpr hq)
    have hi := (List.nodup_iff_injective_get.mp (F.boundaryList_nodup S))
      ((hget j hjl).trans hj)
    rw [← hi, cycleOffset_advance o (hjl.trans_lt hlen)]
    exact hjl
  · intro hq
    exact hs.mp (cycleAdvance_offset o q ▸ (hget _ hq).symm ▸ p.getVert_mem_support _)

/-- Consecutive segment intervals share their join index, and the
two segments together do not exhaust the full cyclic order. -/
theorem face_intervals_align (S : LadderSubdivision G) (F : LadderFace)
    {e f : LadderEdge} (hef : e ≠ f) (r s : Bool)
    (o t : Fin (F.boundaryList S).length)
    (h₀ : ∀ j ≤ (directedPath S (e, r)).length,
      (F.boundaryList S).get (cycleAdvance o j) = (directedPath S (e, r)).getVert j)
    (h₁ : ∀ j ≤ (directedPath S (f, s)).length,
      (F.boundaryList S).get (cycleAdvance t j) = (directedPath S (f, s)).getVert j)
    (hjoin : (directedPath S (e, r)).getVert (directedPath S (e, r)).length =
      (directedPath S (f, s)).getVert 0)
    (hlen : (directedPath S (e, r)).length < (F.boundaryList S).length) :
    cycleAdvance o (directedPath S (e, r)).length = t ∧
      (directedPath S (e, r)).length + (directedPath S (f, s)).length <
        (F.boundaryList S).length := by
  let p := directedPath S (e, r)
  let q := directedPath S (f, s)
  let L := F.boundaryList S
  let n := L.length
  change p.length < n at hlen
  have hget := List.nodup_iff_injective_get.mp (F.boundaryList_nodup S)
  have ht : cycleAdvance o p.length = t := by
    apply hget
    exact (h₀ _ le_rfl).trans (hjoin.trans ((h₁ 0 (Nat.zero_le _)).symm.trans
      (congrArg L.get (cycleAdvance_zero t))))
  have hsum : p.length + q.length < n := by
    by_contra! hbad
    have hj : n - p.length ≤ q.length := by omega
    have he : cycleAdvance t (n - p.length) = o := by
      rw [← ht, cycleAdvance_add, Nat.add_sub_of_le hlen.le, cycleAdvance_length]
    have hstart : L.get o ∈ segmentVerts S e := directed_mem_segment r |>.mp (by
      rw [← cycleAdvance_zero o, h₀ 0 (Nat.zero_le _)]
      exact p.getVert_mem_support 0)
    have hstart' : L.get o ∈ segmentVerts S f := directed_mem_segment s |>.mp
      (he ▸ (h₁ _ hj).symm ▸ q.getVert_mem_support _)
    have hmid : L.get t ∈ segmentVerts S e :=
      directed_mem_segment r |>.mp (ht ▸ (h₀ _ le_rfl).symm ▸ p.getVert_mem_support p.length)
    have hmid' : L.get t ∈ segmentVerts S f := directed_mem_segment s |>.mp (by
      rw [← cycleAdvance_zero t, h₁ 0 (Nat.zero_le _)]
      exact q.getVert_mem_support 0)
    have hne : L.get o ≠ L.get t := by
      intro h
      have he' := hget h
      have hh := congrArg (cycleOffset o) (ht.trans he'.symm)
      have ho : cycleOffset o o = 0 := (congrArg (cycleOffset o) (cycleAdvance_zero o)).symm.trans
        (cycleOffset_advance o (Nat.zero_lt_of_lt o.isLt))
      rw [cycleOffset_advance o hlen, ho] at hh
      exact directedPath_nonnil S (e, r) (Walk.length_eq_zero_iff.mp hh)
    exact hef (segment_eq_of_two_common S hne hstart hmid hstart' hmid')
  exact ⟨ht, hsum⟩

/-- Membership in the second of two aligned closed intervals, measured
from the first interval's starting index. -/
theorem face_second_interval_iff (S : LadderSubdivision G) (F : LadderFace)
    (f : LadderEdge) (s : Bool) (o t j : Fin (F.boundaryList S).length) (len : ℕ)
    (ht : cycleAdvance o len = t)
    (hlen : len + (directedPath S (f, s)).length < (F.boundaryList S).length)
    (h₁ : ∀ k ≤ (directedPath S (f, s)).length,
      (F.boundaryList S).get (cycleAdvance t k) = (directedPath S (f, s)).getVert k) :
    (F.boundaryList S).get j ∈ segmentVerts S f ↔
      len ≤ cycleOffset o j ∧ cycleOffset o j ≤ len + (directedPath S (f, s)).length := by
  have hinj := List.nodup_iff_injective_get.mp (F.boundaryList_nodup S)
  constructor
  · intro h
    obtain ⟨k, hk, hk'⟩ := Walk.mem_support_iff_exists_getVert.mp ((directed_mem_segment s).mpr h)
    have hj := hinj ((h₁ k hk').trans hk)
    rw [← ht, cycleAdvance_add] at hj
    rw [← hj, cycleOffset_advance o ((Nat.add_le_add_left hk' len).trans_lt hlen)]
    exact ⟨Nat.le_add_right .., Nat.add_le_add_left hk' len⟩
  · rintro ⟨hlo, hhi⟩
    let k := cycleOffset o j - len
    have hk : k ≤ (directedPath S (f, s)).length := by dsimp only [k]; omega
    have he : cycleAdvance t k = j := by
      rw [← ht, cycleAdvance_add, show len + k = cycleOffset o j from Nat.add_sub_of_le hlo,
        cycleAdvance_offset]
    rw [← he, h₁ k hk]
    exact (directed_mem_segment s).mp ((directedPath S (f, s)).getVert_mem_support k)

/-- Two different consecutive segments concatenate as cyclic
intervals. An attachment outside both segments occurs after all
four feet encountered on their traversal. -/
theorem exists_face_ordered_two_segment_feet (S : LadderSubdivision G) (F : LadderFace)
    {e f : LadderEdge} (hef : e ≠ f) (r s : Bool)
    (o t : Fin (F.boundaryList S).length)
    (h₀ : ∀ j ≤ (directedPath S (e, r)).length,
      (F.boundaryList S).get (cycleAdvance o j) = (directedPath S (e, r)).getVert j)
    (h₁ : ∀ j ≤ (directedPath S (f, s)).length,
      (F.boundaryList S).get (cycleAdvance t j) = (directedPath S (f, s)).getVert j)
    (hjoin : (directedPath S (e, r)).getVert (directedPath S (e, r)).length =
      (directedPath S (f, s)).getVert 0)
    (hlen : (directedPath S (e, r)).length < (F.boundaryList S).length)
    {i₀ i₁ i₂ i₃ : ℕ} (hi₀ : i₀ < i₁) (hi₁ : i₁ < (directedPath S (e, r)).length)
    (hi₂ : i₂ < i₃) (hi₃ : i₃ ≤ (directedPath S (f, s)).length)
    {y : V} (hy : y ∈ F.boundary S) (hy₀ : y ∉ segmentVerts S e) (hy₁ : y ∉ segmentVerts S f) :
    ∃ ix : Fin 5 → Fin (F.boundaryList S).length,
      StrictMono (fun j => cycleOffset o (ix j)) ∧
        ∀ j, (F.boundaryList S).get (ix j) =
          ![(directedPath S (e, r)).getVert i₀, (directedPath S (e, r)).getVert i₁,
            (directedPath S (f, s)).getVert i₂, (directedPath S (f, s)).getVert i₃, y] j := by
  let p := directedPath S (e, r)
  let q := directedPath S (f, s)
  let L := F.boundaryList S
  let n := L.length
  change i₁ < p.length at hi₁
  change i₃ ≤ q.length at hi₃
  obtain ⟨ht, hsum⟩ := face_intervals_align S F hef r s o t h₀ h₁ hjoin hlen
  change cycleAdvance o p.length = t at ht
  change p.length + q.length < n at hsum
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((F.mem_boundaryList S y).mpr hy)
  have hj' : p.length + q.length < cycleOffset o j := by
    by_contra! hbad
    let k := cycleOffset o j
    have hk : cycleAdvance o k = j := cycleAdvance_offset o j
    by_cases h : k ≤ p.length
    · apply hy₀
      rw [← hj, ← hk, h₀ k h]
      exact (directed_mem_segment r).mp (p.getVert_mem_support k)
    · have hq : k - p.length ≤ q.length := by omega
      have he : cycleAdvance t (k - p.length) = j := by
        rw [← ht, cycleAdvance_add, Nat.add_sub_of_le (Nat.le_of_not_ge h), hk]
      apply hy₁
      rw [← hj, ← he, h₁ _ hq]
      exact (directed_mem_segment s).mp (q.getVert_mem_support _)
  let ix : Fin 5 → Fin n := ![cycleAdvance o i₀, cycleAdvance o i₁,
    cycleAdvance o (p.length + i₂), cycleAdvance o (p.length + i₃), j]
  have hlt₀ : i₀ < n := by omega
  have hlt₁ : i₁ < n := by omega
  have hlt₂ : p.length + i₂ < n := by omega
  have hlt₃ : p.length + i₃ < n := by omega
  refine ⟨ix, Fin.strictMono_iff_lt_succ.mpr ?_, ?_⟩
  · intro k
    fin_cases k
    · change cycleOffset o (cycleAdvance o i₀) < cycleOffset o (cycleAdvance o i₁)
      rwa [cycleOffset_advance o hlt₀, cycleOffset_advance o hlt₁]
    · change cycleOffset o (cycleAdvance o i₁) < cycleOffset o (cycleAdvance o (p.length + i₂))
      rw [cycleOffset_advance o hlt₁, cycleOffset_advance o hlt₂]
      omega
    · change cycleOffset o (cycleAdvance o (p.length + i₂)) <
        cycleOffset o (cycleAdvance o (p.length + i₃))
      rw [cycleOffset_advance o hlt₂, cycleOffset_advance o hlt₃]
      omega
    · change cycleOffset o (cycleAdvance o (p.length + i₃)) < cycleOffset o j
      rw [cycleOffset_advance o hlt₃]
      omega
  · intro k
    fin_cases k
    · exact h₀ i₀ (show i₀ ≤ p.length from hi₀.le.trans hi₁.le)
    · exact h₀ _ hi₁.le
    · change L.get (cycleAdvance o (p.length + i₂)) = q.getVert i₂
      rw [← cycleAdvance_add, ht]
      exact h₁ _ (hi₂.le.trans hi₃)
    · change L.get (cycleAdvance o (p.length + i₃)) = q.getVert i₃
      rw [← cycleAdvance_add, ht]
      exact h₁ _ hi₃
    · exact hj

end Paper2.ExtNT2016
