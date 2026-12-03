module

public import Paper2.ExtNT2016.AdjacentCrossReduction
public import Paper2.ExtNT2016.AdjacentExceptionalCores
public import Paper2.ExtNT2016.AdjacentExceptionalEscape
public import Paper2.ExtNT2016.AdjacentExceptionalShared
public import Paper2.ExtNT2016.SameSegmentAdjacent

/-! The local and nonlocal outcomes of the adjacent same-segment exception. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

/-- In the adjacent exception one bridge touches both outer feet and
the common branch, while the other joins the two inner feet. If neither
bridge leaves the star, the two resulting cores suffice. An attachment
outside the star on the same face instead supplies an escaping diagonal. -/
theorem hasK7Minor_of_oriented_adjacent_exception [Finite V] (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a)) (hcon : IsKConnected 6 G)
    (s : Fin 2) (i : Fin 104) (σ : Fin 3 ≃ Fin 3) {F : LadderFace}
    (r u : Bool) (o t : Fin (F.boundaryList S).length)
    (hfinish : DirectedSegment.finish ((starEdgeAt s i (σ 0)).val, r) = (s, i + 1))
    (hstart : DirectedSegment.start ((starEdgeAt s i (σ 1)).val, u) = (s, i + 1))
    (letP : ∀ k ≤ (directedPath S ((starEdgeAt s i (σ 0)).val, r)).length,
      (F.boundaryList S).get (cycleAdvance o k) =
        (directedPath S ((starEdgeAt s i (σ 0)).val, r)).getVert k)
    (letQ : ∀ k ≤ (directedPath S ((starEdgeAt s i (σ 1)).val, u)).length,
      (F.boundaryList S).get (cycleAdvance t k) =
        (directedPath S ((starEdgeAt s i (σ 1)).val, u)).getVert k)
    (hlen : (directedPath S ((starEdgeAt s i (σ 0)).val, r)).length < (F.boundaryList S).length)
    {a b d z : ℕ}
    (hab : a < b) (hb : b < (directedPath S ((starEdgeAt s i (σ 0)).val, r)).length)
    (hd : 0 < d) (hdz : d < z) (hz : z ≤ (directedPath S ((starEdgeAt s i (σ 1)).val, u)).length)
    (Q : OffLadderPath S ((directedPath S ((starEdgeAt s i (σ 0)).val, r)).getVert b)
      ((directedPath S ((starEdgeAt s i (σ 1)).val, u)).getVert d))
    (hQZ : ∀ x ∈ Q.walk.support, x ∉ range hubs)
    (D : Set V) (hD : D ⊆ (S.carrier.verts ∪ range hubs)ᶜ) (hconn : (G.induce D).Connected)
    (hDQ : Disjoint D {x | x ∈ Q.walk.support})
    (hDa : ∃ x ∈ D, G.Adj ((directedPath S ((starEdgeAt s i (σ 0)).val, r)).getVert a) x)
    (hDc : ∃ x ∈ D, G.Adj (S.vertex (s, i + 1)) x)
    (hDz : ∃ x ∈ D, G.Adj ((directedPath S ((starEdgeAt s i (σ 1)).val, u)).getVert z) x)
    (hMode : AdjacentExceptionAlternative S hubs (s, i + 1) F D Q) : HasK7Minor G := by
  classical
  let v : LadderVertex := (s, i + 1)
  let E := starEdgeAt s i (σ 0)
  let J := starEdgeAt s i (σ 1)
  let p := directedPath S (E.val, r)
  let w := directedPath S (J.val, u)
  let L := F.boundaryList S
  change b < p.length at hb
  change z ≤ w.length at hz
  change p.length < L.length at hlen
  have hn : σ 0 ≠ σ 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (σ.injective h)
  have hEJ : E.val ≠ J.val := fun h => hn ((starEdgeAt s i).injective (Subtype.ext h))
  have hpv : p.getVert p.length = S.vertex v := (Walk.getVert_length p).trans (congrArg S.vertex hfinish)
  have hwv : w.getVert 0 = S.vertex v := (Walk.getVert_zero w).trans (congrArg S.vertex hstart)
  obtain ⟨ht, htotal⟩ := face_intervals_align S F hEJ r u o t letP letQ (hpv.trans hwv.symm) hlen
  change p.length + w.length < L.length at htotal
  have hcv : S.vertex v ∈ F.boundary S := (F.mem_boundaryList S _).mp
    ((letP _ le_rfl).trans hpv ▸ List.get_mem _ (cycleAdvance o p.length))
  obtain ⟨hle, hgetE⟩ := oldArm_getVert_of_finish (S := S) E r hfinish
  obtain ⟨hlj, hgetJ⟩ := oldArm_getVert_of_start (S := S) J u hstart
  have hwa : (starArmAt S s i (σ 0)).getVert (p.length - a) = p.getVert a :=
    hgetE a (hab.le.trans hb.le)
  have hwb : (starArmAt S s i (σ 0)).getVert (p.length - b) = p.getVert b := hgetE b hb.le
  have hwd : (starArmAt S s i (σ 1)).getVert d = w.getVert d := hgetJ d
  have hwz : (starArmAt S s i (σ 1)).getVert z = w.getVert z := hgetJ z
  have haV : p.getVert a ≠ S.vertex v := by
    intro h
    have hlim : p.length - a ≤ (starArmAt S s i (σ 0)).length := hle.symm ▸ Nat.sub_le ..
    have hzero := ((starArmAt_path S s i (σ 0)).getVert_eq_start_iff hlim).mp (hwa.trans h)
    change p.length - a = 0 at hzero
    omega
  have hzV : w.getVert z ≠ S.vertex v := by
    intro h
    have hlim : z ≤ (starArmAt S s i (σ 1)).length := hlj.symm ▸ hz
    have hzero := ((starArmAt_path S s i (σ 1)).getVert_eq_start_iff hlim).mp (hwz.trans h)
    omega
  have hsecond (k : ℕ) (hk : k ≤ w.length) : L.get (cycleAdvance o (p.length + k)) = w.getVert k := by
    rw [← cycleAdvance_add, ht]
    exact letQ k hk
  have outside_position {y : V} (hy : y ∈ F.boundary S) (hyv : y ∉ starVertices S v) :
      ∃ j : Fin L.length, L.get j = y ∧ p.length + w.length < cycleOffset o j := by
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((F.mem_boundaryList S y).mpr hy)
    refine ⟨j, hj, ?_⟩
    let k := cycleOffset o j
    change p.length + w.length < k
    by_contra! h
    have hidx := cycleAdvance_offset o j
    by_cases h₀ : k ≤ p.length
    · apply hyv
      refine ⟨E.val, E.property, ?_⟩
      have he : y = p.getVert k := hj.symm.trans (hidx ▸ letP k h₀)
      exact he.symm ▸ directedPath_getVert_mem_segment S (E.val, r) k
    · have h₁ : k - p.length ≤ w.length := by omega
      have he : y = w.getVert (k - p.length) := by
        have ht' := hsecond _ h₁
        rw [Nat.add_sub_of_le (Nat.le_of_not_ge h₀), hidx] at ht'
        exact hj.symm.trans ht'
      exact hyv ⟨J.val, J.property, he.symm ▸ directedPath_getVert_mem_segment S (J.val, u) _⟩
  let B := RetainedVanes.ofCast M (fun j : nonincidentMarks v => Classical.choice (exists_vaneBag M j.val))
  have haway {x y : V} (P : OffLadderPath S x y) {z : V} (hz : z ∈ S.carrier.verts)
      (h₀ : z ≠ x) (h₁ : z ≠ y) : z ∉ P.walk.support :=
    fun h => P.internal_off z h h₀ h₁ hz
  have hcarrierE (k : ℕ) : p.getVert k ∈ S.carrier.verts :=
    segment_subset S E.val (directedPath_getVert_mem_segment S (E.val, r) k)
  have hcarrierJ (k : ℕ) : w.getVert k ∈ S.carrier.verts :=
    segment_subset S J.val (directedPath_getVert_mem_segment S (J.val, u) k)
  have hbI : p.getVert b ∈ S.interior E.val :=
    directedPath_interior S (E.val, r) (show 0 < b by omega) hb
  have hdI : w.getVert d ∈ S.interior J.val := directedPath_interior S (J.val, u) hd (hdz.trans_le hz)
  have hbV : p.getVert b ≠ S.vertex v := by
    have hlim : p.length - b ≤ (starArmAt S s i (σ 0)).length := hle.symm ▸ Nat.sub_le ..
    intro h
    have hzero := ((starArmAt_path S s i (σ 0)).getVert_eq_start_iff hlim).mp (hwb.trans h)
    change p.length - b = 0 at hzero
    omega
  have hdV : w.getVert d ≠ S.vertex v := by
    have hlim : d ≤ (starArmAt S s i (σ 1)).length := hlj.symm ▸ (hdz.le.trans hz)
    exact fun h => hd.ne' (((starArmAt_path S s i (σ 1)).getVert_eq_start_iff hlim).mp (hwd.trans h))
  rcases hMode with hMode | ⟨y, hy, hyv, hDy⟩
  · rcases hMode with ⟨hDloc, hQloc⟩ | ⟨y, hy, hyv, D', hD', hconn', hDD', hD'b, hD'y⟩
    · let W := starArmAt S s i
      let n (j : Fin 3) := if j = σ 0 then p.length - a else if j = σ 1 then z else 0
      have hbound (j : Fin 3) : n j ≤ (W j).length := by
        by_cases h : j = σ 0
        · subst j
          change n (σ 0) ≤ (LadderStarArms.oldArm S E).length
          simpa only [n, ite_eq_left rfl, hle] using Nat.sub_le p.length a
        · by_cases h' : j = σ 1
          · subst j
            change n (σ 1) ≤ (LadderStarArms.oldArm S J).length
            simpa only [n, ite_eq_right h, hlj, ite_true] using hz
          · simp [n, h, h']
      let ranks (j : Fin 3) : Fin ((W j).length + 1) := ⟨n j, Nat.lt_succ_of_le (hbound j)⟩
      have h₀ : (ranks (σ 0)).val = p.length - a := by simp [ranks, n]
      have h₁ : (ranks (σ 1)).val = z := by simp [ranks, n, hn.symm]
      have h₂ : (ranks (σ 2)).val = 0 := by
        have ne₀ : σ 2 ≠ σ 0 := fun h => (by decide : (2 : Fin 3) ≠ 0) (σ.injective h)
        have ne₁ : σ 2 ≠ σ 1 := fun h => (by decide : (2 : Fin 3) ≠ 1) (σ.injective h)
        simp [ranks, n, ne₀, ne₁]
      let Q' : OffLadderPath S ((W (σ 0)).getVert (p.length - b)) ((W (σ 1)).getVert d) :=
        hwb.symm ▸ hwd.symm ▸ Q
      have hQ' : Q'.walk.support = Q.walk.support := Q.support_transport _ _
      have hI : walkInterior Q'.walk = walkInterior Q.walk := by
        ext x
        change _ ∧ x ≠ (W (σ 0)).getVert (p.length - b) ∧ x ≠ (W (σ 1)).getVert d ↔
          _ ∧ x ≠ p.getVert b ∧ x ≠ w.getVert d
        rw [hQ']
        constructor
        · rintro ⟨h, h₀, h₁⟩
          exact ⟨h, fun he => h₀ (he.trans hwb.symm), fun he => h₁ (he.trans hwd.symm)⟩
        · rintro ⟨h, h₀, h₁⟩
          exact ⟨h, fun he => h₀ (he.trans hwb), fun he => h₁ (he.trans hwd)⟩
      refine hasK7Minor_of_local_adjacent_exception M hM hcon s i σ ranks h₂
        (a := p.length - b) (b := d) (by omega)
        (by rw [h₀]; omega) hd (by rw [h₁]; exact hdz) Q' (hI.symm ▸ hQloc)
        D hconn hDloc ?_ ?_
      · exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp hDQ hx (hQ' ▸ hy)
      · intro j
        obtain ⟨k, rfl⟩ := σ.surjective j
        fin_cases k
        · change ∃ x ∈ D, G.Adj x ((W (σ 0)).getVert (ranks (σ 0)).val)
          rw [h₀, hwa]
          obtain ⟨x, hx, he⟩ := hDa
          exact ⟨x, hx, he.symm⟩
        · change ∃ x ∈ D, G.Adj x ((W (σ 1)).getVert (ranks (σ 1)).val)
          rw [h₁, hwz]
          obtain ⟨x, hx, he⟩ := hDz
          exact ⟨x, hx, he.symm⟩
        · change ∃ x ∈ D, G.Adj x ((W (σ 2)).getVert (ranks (σ 2)).val)
          rw [h₂, Walk.getVert_zero]
          obtain ⟨x, hx, he⟩ := hDc
          exact ⟨x, hx, he.symm⟩
    · obtain ⟨j, hj, hjout⟩ := outside_position hy hyv
      have hSep : p.getVert a ≠ w.getVert z := by
        intro h
        exact hEJ (segment_eq_of_two_common S haV
          (directedPath_getVert_mem_segment S (E.val, r) a) ((branch_on_edge S v E.val).mpr E.property)
          (h.symm ▸ directedPath_getVert_mem_segment S (J.val, u) z) ((branch_on_edge S v J.val).mpr J.property))
      obtain ⟨P, hP⟩ := exists_offLadderPath_through_core (S := S) (hcarrierE a) (hcarrierJ z) hSep
        (fun _ h hx => hD h (Or.inl hx)) hconn hDa hDz
      let q : Fin 4 → Fin L.length := ![cycleAdvance o a, cycleAdvance o b, cycleAdvance o (p.length + z), j]
      have hq : StrictMono fun k => cycleOffset o (q k) := by
        apply Fin.strictMono_iff_lt_succ.mpr
        intro k
        fin_cases k
        · change cycleOffset o (cycleAdvance o a) < cycleOffset o (cycleAdvance o b)
          rwa [cycleOffset_advance o ((hab.trans hb).trans hlen), cycleOffset_advance o (hb.trans hlen)]
        · change cycleOffset o (cycleAdvance o b) < cycleOffset o (cycleAdvance o (p.length + z))
          rw [cycleOffset_advance o (hb.trans hlen),
            cycleOffset_advance o ((Nat.add_le_add_left hz p.length).trans_lt htotal)]
          omega
        · change cycleOffset o (cycleAdvance o (p.length + z)) < cycleOffset o j
          rw [cycleOffset_advance o ((Nat.add_le_add_left hz p.length).trans_lt htotal)]
          omega
      have hP₀ : L.get (q 0) = p.getVert a := letP _ (hab.le.trans hb.le)
      have hP₁ : L.get (q 1) = p.getVert b := letP _ hb.le
      have hP₂ : L.get (q 2) = w.getVert z := hsecond _ hz
      have hP₃ : L.get (q 3) = y := hj
      let P' : OffLadderPath S (L.get (q 0)) (L.get (q 2)) := hP₀.symm ▸ hP₂.symm ▸ P
      have hP' : P'.walk.support = P.walk.support := P.support_transport _ _
      have hAvoid (x : V) (hx : x ∈ P'.walk.support) :
          x = p.getVert a ∨ x = w.getVert z ∨ x ∈ D := by
        by_cases h₀ : x = p.getVert a
        · exact Or.inl h₀
        · by_cases h₂ : x = w.getVert z
          · exact Or.inr (Or.inl h₂)
          · exact Or.inr (Or.inr (hP ⟨hP' ▸ hx, h₀, h₂⟩))
      apply hasK7Minor_of_cyclic_core_escape v B hcv o q hq P' ?_ ?_ ?_
        E.property J.property hEJ (hP₀.symm ▸ directedPath_getVert_mem_segment S (E.val, r) a)
        (hP₂.symm ▸ directedPath_getVert_mem_segment S (J.val, u) z) (hP₀.symm ▸ haV)
        (hP₂.symm ▸ hzV) (Or.inr (Or.inl (hP₁.symm ▸ hbI))) (hP₃.symm ▸ hyv) D' hD' hconn'
        ?_ (hP₁.symm ▸ hD'b) (hP₃.symm ▸ hD'y)
      · intro x hx hZ
        rcases hAvoid x hx with h | h | h
        · exact Set.disjoint_left.mp B.outside hZ (h.symm ▸ hcarrierE a)
        · exact Set.disjoint_left.mp B.outside hZ (h.symm ▸ hcarrierJ z)
        · exact hD h (Or.inr hZ)
      · rw [hP₁, hP']
        apply haway P (hcarrierE b)
        · intro h
          have hin := List.nodup_iff_injective_get.mp (F.boundaryList_nodup S)
            ((letP b hb.le).trans (h.trans (letP a (hab.le.trans hb.le)).symm))
          have hh := congrArg (cycleOffset o) hin
          rw [cycleOffset_advance o (hb.trans hlen),
            cycleOffset_advance o ((hab.trans hb).trans hlen)] at hh
          omega
        · intro h
          have hmem := directedPath_getVert_mem_segment S (J.val, u) z
          rcases end_of_common_segments S hEJ hbI.1 (h.symm ▸ hmem) with he | he
          · exact hbI.2.1 he
          · exact hbI.2.2 he
      · rw [hP₃, hP']
        exact haway P (F.boundary_subset S hy)
          (fun h => hyv ⟨E.val, E.property, h.symm ▸ directedPath_getVert_mem_segment S (E.val, r) a⟩)
          (fun h => hyv ⟨J.val, J.property, h.symm ▸ directedPath_getVert_mem_segment S (J.val, u) z⟩)
      · apply Set.disjoint_left.mpr
        intro x hx hxP
        rcases hAvoid x hxP with h | h | h
        · exact hD' hx (Or.inl (h.symm ▸ hcarrierE a))
        · exact hD' hx (Or.inl (h.symm ▸ hcarrierJ z))
        · exact Set.disjoint_left.mp hDD' hx h
  · obtain ⟨j, hj, hjout⟩ := outside_position hy hyv
    let q : Fin 4 → Fin L.length := ![cycleAdvance o b, cycleAdvance o p.length,
      cycleAdvance o (p.length + d), j]
    have hq : StrictMono fun k => cycleOffset o (q k) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro k
      have hlt : p.length + d < L.length := (Nat.add_le_add_left (hdz.le.trans hz) _).trans_lt htotal
      fin_cases k
      · change cycleOffset o (cycleAdvance o b) < cycleOffset o (cycleAdvance o p.length)
        rwa [cycleOffset_advance o (hb.trans hlen), cycleOffset_advance o hlen]
      · change cycleOffset o (cycleAdvance o p.length) < cycleOffset o (cycleAdvance o (p.length + d))
        rw [cycleOffset_advance o hlen, cycleOffset_advance o hlt]
        omega
      · change cycleOffset o (cycleAdvance o (p.length + d)) < cycleOffset o j
        rw [cycleOffset_advance o hlt]
        omega
    have hP₀ : L.get (q 0) = p.getVert b := letP _ hb.le
    have hP₁ : L.get (q 1) = S.vertex v := (letP _ le_rfl).trans hpv
    have hP₂ : L.get (q 2) = w.getVert d := hsecond _ (hdz.le.trans hz)
    have hP₃ : L.get (q 3) = y := hj
    let Q' : OffLadderPath S (L.get (q 0)) (L.get (q 2)) := hP₀.symm ▸ hP₂.symm ▸ Q
    have hQ' : Q'.walk.support = Q.walk.support := Q.support_transport _ _
    apply hasK7Minor_of_cyclic_core_escape v B hcv o q hq Q' (fun x hx => hQZ x (hQ' ▸ hx))
      ?_ ?_ E.property J.property hEJ (hP₀.symm ▸ hbI.1) (hP₂.symm ▸ hdI.1) (hP₀.symm ▸ hbV)
      (hP₂.symm ▸ hdV) (Or.inl hP₁) (hP₃.symm ▸ hyv) D hD hconn
      ?_ (hP₁.symm ▸ hDc) (hP₃.symm ▸ hDy)
    · rw [hP₁, hQ']
      exact haway Q (branch_mem_carrier S v) hbV.symm hdV.symm
    · rw [hP₃, hQ']
      exact haway Q (F.boundary_subset S hy)
        (fun h => hyv ⟨E.val, E.property, h.symm ▸ hbI.1⟩)
        (fun h => hyv ⟨J.val, J.property, h.symm ▸ hdI.1⟩)
    · exact Set.disjoint_left.mpr fun _ hx hx' => Set.disjoint_left.mp hDQ hx (hQ' ▸ hx')

/-- Transport the oriented exceptional pattern and its allocated
components from the hub-deleted graph to the full cast. -/
theorem hasK7Minor_of_oriented_adjacent_exception_off_hubs [Finite V] (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a)) (hcon : IsKConnected 6 G)
    (hS : S.carrier.verts ⊆ (range hubs)ᶜ)
    (s : Fin 2) (i : Fin 104) (σ : Fin 3 ≃ Fin 3) {F : LadderFace}
    (r u : Bool) (o t : Fin (F.boundaryList (restrictLadder S hS)).length)
    (hfinish : DirectedSegment.finish ((starEdgeAt s i (σ 0)).val, r) = (s, i + 1))
    (hstart : DirectedSegment.start ((starEdgeAt s i (σ 1)).val, u) = (s, i + 1))
    (letP : ∀ k ≤ (directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 0)).val, r)).length,
      (F.boundaryList (restrictLadder S hS)).get (cycleAdvance o k) =
        (directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 0)).val, r)).getVert k)
    (letQ : ∀ k ≤ (directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 1)).val, u)).length,
      (F.boundaryList (restrictLadder S hS)).get (cycleAdvance t k) =
        (directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 1)).val, u)).getVert k)
    (hlen : (directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 0)).val, r)).length <
      (F.boundaryList (restrictLadder S hS)).length)
    {a b d z : ℕ}
    (hab : a < b) (hb : b < (directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 0)).val, r)).length)
    (hd : 0 < d) (hdz : d < z)
    (hz : z ≤ (directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 1)).val, u)).length)
    (Q : OffLadderPath (restrictLadder S hS)
      ((directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 0)).val, r)).getVert b)
      ((directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 1)).val, u)).getVert d))
    (A : FaceAllocation (restrictLadder S hS))
    (hQpatch : ∀ x ∈ Q.walk.support, x ∈ A.patchVerts F)
    (C : LadderComponent (restrictLadder S hS)) (hC : A.componentFace C = F)
    (hCQ : Disjoint (componentVerts C) {x | x ∈ Q.walk.support})
    (hCa : (directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 0)).val, r)).getVert a ∈
      componentAttachments (restrictLadder S hS) C)
    (hCc : (restrictLadder S hS).vertex (s, i + 1) ∈ componentAttachments (restrictLadder S hS) C)
    (hCz : (directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 1)).val, u)).getVert z ∈
      componentAttachments (restrictLadder S hS) C) : HasK7Minor G := by
  classical
  let T := restrictLadder S hS
  let L₀ := F.boundaryList T
  let L := F.boundaryList S
  let E := (starEdgeAt s i (σ 0)).val
  let J := (starEdgeAt s i (σ 1)).val
  let p₀ := directedPath T (E, r)
  let w₀ := directedPath T (J, u)
  let p := directedPath S (E, r)
  let w := directedPath S (J, u)
  let v : LadderVertex := (s, i + 1)
  have hmap : L₀.map Subtype.val = L := restrictLadder_boundaryList S hS F
  have hlen' : L₀.length = L.length := by simpa only [List.length_map] using congrArg List.length hmap
  let liftIndex := Fin.cast hlen'
  have hget (k : Fin L₀.length) : (L₀.get k).val = L.get (liftIndex k) := by
    have he := congrArg (fun l : List V => l[k.val]?) hmap
    change (L₀.map Subtype.val)[k.val]? = L[k.val]? at he
    have h₁ : L₀[k.val]? = some (L₀.get k) := List.getElem?_eq_getElem k.isLt
    have h₂ : L[k.val]? = some (L.get (liftIndex k)) := List.getElem?_eq_getElem (liftIndex k).isLt
    rw [List.getElem?_map, h₁, h₂] at he
    exact Option.some.inj he
  have advance (k : Fin L₀.length) (n : ℕ) :
      liftIndex (cycleAdvance k n) = cycleAdvance (liftIndex k) n := by
    apply Fin.ext
    simp only [liftIndex, Fin.val_cast, cycleAdvance, hlen']
  obtain ⟨hpLen, hpGet⟩ := restrictLadder_directedPath_data S hS (E, r)
  obtain ⟨hwLen, hwGet⟩ := restrictLadder_directedPath_data S hS (J, u)
  have getp (k : ℕ) (hk : k ≤ p.length) : L.get (cycleAdvance (liftIndex o) k) = p.getVert k := by
    rw [← advance, ← hget, letP k (hpLen.symm ▸ hk)]
    exact hpGet k
  have getw (k : ℕ) (hk : k ≤ w.length) : L.get (cycleAdvance (liftIndex t) k) = w.getVert k := by
    rw [← advance, ← hget, letQ k (hwLen.symm ▸ hk)]
    exact hwGet k
  let mapComponent (K : LadderComponent T) := (exteriorIso S hS).connectedComponentEquiv K
  let D (K : LadderComponent T) := componentVerts (mapComponent K)
  have touch {K : LadderComponent T} {x : ↥(range hubs)ᶜ} (h : x ∈ componentAttachments T K) :
      ∃ y ∈ D K, G.Adj x.val y := by
    obtain ⟨_, y, hy, hxy⟩ := h
    exact ⟨y.val, (mappedComponent_mem S hS K y).mp hy, hxy⟩
  have local_or_far (K : LadderComponent T) (hK : A.componentFace K = F) :
      D K ⊆ localExterior S hubs v ∨
        ∃ y ∈ F.boundary S, y ∉ starVertices S v ∧ ∃ z ∈ D K, G.Adj y z := by
    by_cases h : componentFeet S (D K) ⊆ starVertices S v
    · exact Or.inl fun x hx => ⟨mapComponent K, hx, h⟩
    · obtain ⟨y, hy, hyv⟩ := Set.not_subset.mp h
      obtain ⟨hyS, z, hz, hyz⟩ := hy
      let y₀ : ↥(range hubs)ᶜ := ⟨y, hS hyS⟩
      let z₀ : ↥(range hubs)ᶜ := ⟨z, fun hz' => componentVerts_outside (mapComponent K) hz (Or.inr hz')⟩
      have ha : y₀ ∈ componentAttachments T K :=
        ⟨(restrictLadder_mem_carrier S hS y₀).mpr hyS, z₀,
          (mappedComponent_mem S hS K z₀).mpr hz, hyz⟩
      exact Or.inr ⟨y, (boundary_restrict hS F y₀).mp (hK ▸ A.component_feet K ha), hyv, z, hz, hyz⟩
  obtain ⟨Q₀, hQ₀, hQZ⟩ := lift_offLadderPath hS Q
  let Q' : OffLadderPath S (p.getVert b) (w.getVert d) := hpGet b ▸ hwGet d ▸ Q₀
  have hQsup : Q'.walk.support = Q₀.walk.support := Q₀.support_transport _ _
  have hQ' : Q'.walk.support = Q.walk.support.map Subtype.val := hQsup.trans hQ₀
  have hInterior {x : V} (hx : x ∈ walkInterior Q'.walk) :
      ∃ z : ↥(range hubs)ᶜ, z.val = x ∧ z ∈ walkInterior Q.walk := by
    obtain ⟨hx, hxb, hxd⟩ := hx
    change x ∈ Q'.walk.support at hx
    rw [hQ', List.mem_map] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, rfl, hz, fun h => hxb ((congrArg Subtype.val h).trans (hpGet b)),
      fun h => hxd ((congrArg Subtype.val h).trans (hwGet d))⟩
  apply hasK7Minor_of_oriented_adjacent_exception M hM hcon s i σ r u (liftIndex o) (liftIndex t)
    hfinish hstart getp getw (by exact hlen' ▸ hpLen ▸ hlen)
    hab (hpLen ▸ hb) hd hdz (hwLen ▸ hz) Q'
    (fun _ hx => hQZ _ (hQsup ▸ hx)) (D C)
    (fun _ h => componentVerts_outside (mapComponent C) h) (componentVerts_connected (mapComponent C))
    ?_ ?_ (by have hc := touch hCc; rw [restrictLadder_vertex S hS] at hc; exact hc)
    ?_ ?_
  · apply Set.disjoint_left.mpr
    intro x hx hx'
    change x ∈ Q'.walk.support at hx'
    rw [hQ', List.mem_map] at hx'
    obtain ⟨z, hz, rfl⟩ := hx'
    exact Set.disjoint_left.mp hCQ ((mappedComponent_mem S hS C z).mpr hx) hz
  · exact hpGet a ▸ touch hCa
  · exact hwGet z ▸ touch hCz
  · rcases local_or_far C hC with hDloc | hDfar
    · left
      by_cases hl : 1 < Q.walk.length
      · obtain ⟨K, hK, hKb, _⟩ := path_interior_component Q hl
        have hi : Q.walk.getVert 1 ∈ walkInterior Q.walk :=
          ⟨Q.walk.getVert_mem_support _, fun h => (by decide : 1 ≠ 0)
            ((Q.isPath.getVert_eq_start_iff hl.le).mp h),
            fun h => hl.ne ((Q.isPath.getVert_eq_end_iff hl.le).mp h)⟩
        have hmem := hK hi
        have hKface : A.componentFace K = F := by
          rcases hQpatch _ hi.1 with h | ⟨K', hK', hmem'⟩
          · exact (componentVerts_outside K hmem (F.boundary_subset T h)).elim
          · exact (component_eq_of_mem hmem hmem').symm ▸ hK'
        rcases local_or_far K hKface with h | ⟨y, hy, hyv, hyD⟩
        · refine Or.inl ⟨hDloc, fun x hx => ?_⟩
          obtain ⟨z, rfl, hz⟩ := hInterior hx
          exact h ((mappedComponent_mem S hS K z).mp (hK hz))
        · refine Or.inr ⟨y, hy, hyv, D K, fun _ h => componentVerts_outside (mapComponent K) h,
            componentVerts_connected (mapComponent K), ?_, hpGet b ▸ touch hKb, hyD⟩
          apply Set.disjoint_left.mpr
          intro x hx hx'
          have he := component_eq_of_mem hx hx'
          have he' := (exteriorIso S hS).connectedComponentEquiv.injective he
          exact Set.disjoint_left.mp hCQ (he' ▸ hmem) hi.1
      · refine Or.inl ⟨hDloc, fun x hx => ?_⟩
        obtain ⟨z, _, hz⟩ := hInterior hx
        obtain ⟨k, hk, hk'⟩ := Walk.mem_support_iff_exists_getVert.mp hz.1
        have hz' : k ≠ 0 := fun h => hz.2.1 (hk.symm.trans (h.symm ▸ Q.walk.getVert_zero))
        have he : k = Q.walk.length := by omega
        exact (hz.2.2 (hk.symm.trans (he.symm ▸ Q.walk.getVert_length))).elim
    · exact Or.inr hDfar

/-- Transport two disjoint exceptional cores in a common allocated
component to the full cast. -/
theorem hasK7Minor_of_oriented_adjacent_shared_exception_off_hubs [Finite V] (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a)) (hcon : IsKConnected 6 G)
    (hS : S.carrier.verts ⊆ (range hubs)ᶜ)
    (s : Fin 2) (i : Fin 104) (σ : Fin 3 ≃ Fin 3) {F : LadderFace}
    (r u : Bool) (o t : Fin (F.boundaryList (restrictLadder S hS)).length)
    (hfinish : DirectedSegment.finish ((starEdgeAt s i (σ 0)).val, r) = (s, i + 1))
    (hstart : DirectedSegment.start ((starEdgeAt s i (σ 1)).val, u) = (s, i + 1))
    (letP : ∀ k ≤ (directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 0)).val, r)).length,
      (F.boundaryList (restrictLadder S hS)).get (cycleAdvance o k) =
        (directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 0)).val, r)).getVert k)
    (letQ : ∀ k ≤ (directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 1)).val, u)).length,
      (F.boundaryList (restrictLadder S hS)).get (cycleAdvance t k) =
        (directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 1)).val, u)).getVert k)
    (hlen : (directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 0)).val, r)).length <
      (F.boundaryList (restrictLadder S hS)).length)
    {a b d z : ℕ}
    (hab : a < b) (hb : b < (directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 0)).val, r)).length)
    (hd : 0 < d) (hdz : d < z)
    (hz : z ≤ (directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 1)).val, u)).length)
    (Q : OffLadderPath (restrictLadder S hS)
      ((directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 0)).val, r)).getVert b)
      ((directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 1)).val, u)).getVert d))
    (A : FaceAllocation (restrictLadder S hS))
    (C : LadderComponent (restrictLadder S hS)) (hC : A.componentFace C = F)
    (D₀ : Set ↥(range hubs)ᶜ) (hD₀ : ((delete G (range hubs)).induce D₀).Connected)
    (hD₀C : D₀ ⊆ componentVerts C)
    (hD₀Q : Disjoint D₀ {x | x ∈ Q.walk.support})
    (hQC : walkInterior Q.walk ⊆ componentVerts C)
    (hDa : ∃ x ∈ D₀, (delete G (range hubs)).Adj
      ((directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 0)).val, r)).getVert a) x)
    (hDc : ∃ x ∈ D₀, (delete G (range hubs)).Adj ((restrictLadder S hS).vertex (s, i + 1)) x)
    (hDz : ∃ x ∈ D₀, (delete G (range hubs)).Adj
      ((directedPath (restrictLadder S hS) ((starEdgeAt s i (σ 1)).val, u)).getVert z) x) :
    HasK7Minor G := by
  classical
  let T := restrictLadder S hS
  let L₀ := F.boundaryList T
  let L := F.boundaryList S
  let E := (starEdgeAt s i (σ 0)).val
  let J := (starEdgeAt s i (σ 1)).val
  let p₀ := directedPath T (E, r)
  let w₀ := directedPath T (J, u)
  let p := directedPath S (E, r)
  let w := directedPath S (J, u)
  let v : LadderVertex := (s, i + 1)
  have hmap : L₀.map Subtype.val = L := restrictLadder_boundaryList S hS F
  have hlen' : L₀.length = L.length := by simpa only [List.length_map] using congrArg List.length hmap
  let liftIndex := Fin.cast hlen'
  have hget (k : Fin L₀.length) : (L₀.get k).val = L.get (liftIndex k) := by
    have he := congrArg (fun l : List V => l[k.val]?) hmap
    change (L₀.map Subtype.val)[k.val]? = L[k.val]? at he
    have h₁ : L₀[k.val]? = some (L₀.get k) := List.getElem?_eq_getElem k.isLt
    have h₂ : L[k.val]? = some (L.get (liftIndex k)) := List.getElem?_eq_getElem (liftIndex k).isLt
    rw [List.getElem?_map, h₁, h₂] at he
    exact Option.some.inj he
  have advance (k : Fin L₀.length) (n : ℕ) :
      liftIndex (cycleAdvance k n) = cycleAdvance (liftIndex k) n := by
    apply Fin.ext
    simp only [liftIndex, Fin.val_cast, cycleAdvance, hlen']
  obtain ⟨hpLen, hpGet⟩ := restrictLadder_directedPath_data S hS (E, r)
  obtain ⟨hwLen, hwGet⟩ := restrictLadder_directedPath_data S hS (J, u)
  have getp (k : ℕ) (hk : k ≤ p.length) : L.get (cycleAdvance (liftIndex o) k) = p.getVert k := by
    rw [← advance, ← hget, letP k (hpLen.symm ▸ hk)]
    exact hpGet k
  have getw (k : ℕ) (hk : k ≤ w.length) : L.get (cycleAdvance (liftIndex t) k) = w.getVert k := by
    rw [← advance, ← hget, letQ k (hwLen.symm ▸ hk)]
    exact hwGet k
  let mapComponent (K : LadderComponent T) := (exteriorIso S hS).connectedComponentEquiv K
  let D (K : LadderComponent T) := componentVerts (mapComponent K)
  have local_or_far (K : LadderComponent T) (hK : A.componentFace K = F) :
      D K ⊆ localExterior S hubs v ∨
        ∃ y ∈ F.boundary S, y ∉ starVertices S v ∧ ∃ z ∈ D K, G.Adj y z := by
    by_cases h : componentFeet S (D K) ⊆ starVertices S v
    · exact Or.inl fun x hx => ⟨mapComponent K, hx, h⟩
    · obtain ⟨y, hy, hyv⟩ := Set.not_subset.mp h
      obtain ⟨hyS, z, hz, hyz⟩ := hy
      let y₀ : ↥(range hubs)ᶜ := ⟨y, hS hyS⟩
      let z₀ : ↥(range hubs)ᶜ := ⟨z, fun hz' => componentVerts_outside (mapComponent K) hz (Or.inr hz')⟩
      have ha : y₀ ∈ componentAttachments T K :=
        ⟨(restrictLadder_mem_carrier S hS y₀).mpr hyS, z₀,
          (mappedComponent_mem S hS K z₀).mpr hz, hyz⟩
      exact Or.inr ⟨y, (boundary_restrict hS F y₀).mp (hK ▸ A.component_feet K ha), hyv, z, hz, hyz⟩
  obtain ⟨Q₀, hQ₀, hQZ⟩ := lift_offLadderPath hS Q
  let Q' : OffLadderPath S (p.getVert b) (w.getVert d) := hpGet b ▸ hwGet d ▸ Q₀
  have hQsup : Q'.walk.support = Q₀.walk.support := Q₀.support_transport _ _
  have hQ' : Q'.walk.support = Q.walk.support.map Subtype.val := hQsup.trans hQ₀
  have hInterior {x : V} (hx : x ∈ walkInterior Q'.walk) :
      ∃ z : ↥(range hubs)ᶜ, z.val = x ∧ z ∈ walkInterior Q.walk := by
    obtain ⟨hx, hxb, hxd⟩ := hx
    change x ∈ Q'.walk.support at hx
    rw [hQ', List.mem_map] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, rfl, hz, fun h => hxb ((congrArg Subtype.val h).trans (hpGet b)),
      fun h => hxd ((congrArg Subtype.val h).trans (hwGet d))⟩
  let B := Subtype.val '' D₀
  let f : (delete G (range hubs)).induce D₀ →g G.induce B :=
    ⟨fun x => ⟨x.val.val, x.val, x.property, rfl⟩, fun h => h⟩
  have hfs : Function.Surjective f := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hBconn := hD₀.map f hfs
  have hBC : B ⊆ D C := by
    rintro _ ⟨x, hx, rfl⟩
    exact (mappedComponent_mem S hS C x).mp (hD₀C hx)
  have hQC' : walkInterior Q'.walk ⊆ D C := by
    intro x hx
    obtain ⟨z, rfl, hz⟩ := hInterior hx
    exact (mappedComponent_mem S hS C z).mp (hQC hz)
  have hBQ : Disjoint B {x | x ∈ Q'.walk.support} := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ hz'
    change z.val ∈ Q'.walk.support at hz'
    rw [hQ', List.mem_map] at hz'
    obtain ⟨w, hw, hwz⟩ := hz'
    exact Set.disjoint_left.mp hD₀Q hz (Subtype.ext hwz ▸ hw)
  have hHit {x : ↥(range hubs)ᶜ} (h : ∃ u ∈ D₀, (delete G (range hubs)).Adj x u) :
      ∃ u ∈ B, G.Adj x.val u := by
    obtain ⟨u, hu, hxu⟩ := h
    exact ⟨u.val, ⟨u, hu, rfl⟩, hxu⟩
  obtain ⟨D', hD'C, hBD', hD'conn, hD'Q, hMode⟩ :=
    exists_adjacent_exception_alternative_of_shared_component v F Q'
      (componentVerts_connected (mapComponent C)) (fun _ h => componentVerts_outside (mapComponent C) h)
      hBconn hBC hQC' hBQ (local_or_far C hC)
  have lifted {x : ↥(range hubs)ᶜ} (h : ∃ u ∈ D₀, (delete G (range hubs)).Adj x u) :
      ∃ u ∈ D', G.Adj x.val u := by
    obtain ⟨u, hu, hxu⟩ := hHit h
    exact ⟨u, hBD' hu, hxu⟩
  refine hasK7Minor_of_oriented_adjacent_exception M hM hcon s i σ r u (liftIndex o) (liftIndex t)
    hfinish hstart getp getw (by exact hlen' ▸ hpLen ▸ hlen)
    hab (hpLen ▸ hb) hd hdz (hwLen ▸ hz) Q'
    (fun _ hx => hQZ _ (hQsup ▸ hx)) D'
    (fun _ h => componentVerts_outside (mapComponent C) (hD'C h)) hD'conn hD'Q
    (hpGet a ▸ lifted hDa) ?_ (hwGet z ▸ lifted hDz) hMode
  have hc := lifted hDc
  rw [restrictLadder_vertex S hS] at hc
  exact hc

private theorem cycleAdvance_full_length {n : ℕ} (o : Fin n) : cycleAdvance o n = o := by
  apply Fin.ext
  simp only [cycleAdvance, Nat.add_mod_right, Nat.mod_eq_of_lt o.isLt]

private theorem sameSegment_adjacent_geometry {result : Prop}
    (hS : S.carrier.verts ⊆ (range hubs)ᶜ) {F : LadderFace}
    {o : Fin (F.boundaryList (restrictLadder S hS)).length}
    (X : SameSegmentCyclicCross (restrictLadder S hS) F o)
    {e f : LadderEdge} (idx : Fin (F.boundaryList (restrictLadder S hS)).length)
    (hfe : f ≠ e)
    (hfOn : (F.boundaryList (restrictLadder S hS)).get idx ∈ segmentVerts (restrictLadder S hS) f)
    (hfOff : (F.boundaryList (restrictLadder S hS)).get idx ∉ segmentVerts (restrictLadder S hS) e)
    (hSide : (X.foot 0 ∈ segmentVerts (restrictLadder S hS) f ∧ cycleOffset o idx < cycleOffset o (X.q 3)) ∨
      (X.foot 2 ∈ segmentVerts (restrictLadder S hS) f ∧ cycleOffset o (X.q 3) < cycleOffset o idx))
    (rev : Bool)
    (hGet : ∀ k ≤ (directedPath (restrictLadder S hS) (e, rev)).length,
      (F.boundaryList (restrictLadder S hS)).get (cycleAdvance o k) =
        (directedPath (restrictLadder S hS) (e, rev)).getVert k)
    (hInterval : ∀ k, (F.boundaryList (restrictLadder S hS)).get k ∈
      segmentVerts (restrictLadder S hS) e ↔ cycleOffset o k ≤
        (directedPath (restrictLadder S hS) (e, rev)).length)
    (ha : X.foot 0 ∈ segmentVerts (restrictLadder S hS) e)
    (hb : X.foot 1 ∈ segmentVerts (restrictLadder S hS) e)
    (hc : X.foot 2 ∈ segmentVerts (restrictLadder S hS) e)
    (hd : X.foot 3 ∉ segmentVerts (restrictLadder S hS) e)
    (run : let T := restrictLadder S hS
      let L := F.boundaryList T
      let n := L.length
      ∀ {g j : LadderEdge} (v : LadderVertex) (_hg : g.incidentTo v) (_hj : j.incidentTo v)
      (_hgJ : g ≠ j) (b₀ b₁ : Bool) (o₀ o₁ : Fin n)
      (_hgV : DirectedSegment.finish (g, b₀) = v) (_hjV : DirectedSegment.start (j, b₁) = v)
      (_hG : ∀ k ≤ (directedPath T (g, b₀)).length,
        L.get (cycleAdvance o₀ k) = (directedPath T (g, b₀)).getVert k)
      (_hJ : ∀ k ≤ (directedPath T (j, b₁)).length,
        L.get (cycleAdvance o₁ k) = (directedPath T (j, b₁)).getVert k)
      (_hgLen : (directedPath T (g, b₀)).length < n)
      {a b d z : ℕ}
      (_hab : a < b) (_hb' : b < (directedPath T (g, b₀)).length)
      (_hd' : 0 < d) (_hdz : d < z) (_hz' : z ≤ (directedPath T (j, b₁)).length)
      (Q : OffLadderPath T ((directedPath T (g, b₀)).getVert b) ((directedPath T (j, b₁)).getVert d))
      (_hQ : Q.walk.support = X.second.walk.support ∨ Q.walk.support = X.second.walk.support.reverse)
      (_hD₀ : (directedPath T (g, b₀)).getVert a ∈ ({X.foot 0, X.foot 2, L.get idx} : Set ↥(range hubs)ᶜ))
      (_hDv : T.vertex v ∈ ({X.foot 0, X.foot 2, L.get idx} : Set ↥(range hubs)ᶜ))
      (_hD₁ : (directedPath T (j, b₁)).getVert z ∈ ({X.foot 0, X.foot 2, L.get idx} : Set ↥(range hubs)ᶜ)), result) : result := by
  classical
  let T := restrictLadder S hS
  let L := F.boundaryList T
  let n := L.length
  let p := directedPath T (e, rev)
  have get_inj : Function.Injective L.get := List.nodup_iff_injective_get.mp (F.boundaryList_nodup T)
  have hn := Nat.zero_lt_of_lt o.isLt
  have hzero : cycleOffset o o = 0 := (congrArg (cycleOffset o) (cycleAdvance_zero o)).symm.trans
    (cycleOffset_advance o hn)
  have hlen : p.length < n := by
    have hp : p.IsPath := by
      change (directedPath T (e, rev)).IsPath
      cases rev
      · exact T.isPath e
      · exact (T.isPath e).reverse
    by_contra! h
    have he := hGet n h
    rw [cycleAdvance_full_length] at he
    have hz := hGet 0 (Nat.zero_le _)
    rw [cycleAdvance_zero] at hz
    exact (Nat.ne_of_gt hn) (hp.getVert_injOn h (Nat.zero_le _) (he.symm.trans hz))
  have hdE : X.foot 3 ∈ segmentVerts T f := sameSegment_fourth_on_adjacent_edge X f idx hfe hfOn hfOff hSide rev hGet hInterval hlen ha hc hd
  have foot_mem (j : Fin 4) : X.foot j ∈ F.boundary T :=
    (F.mem_boundaryList T _).mp (List.get_mem _ (X.q j))
  have z_mem : L.get idx ∈ F.boundary T := (F.mem_boundaryList T _).mp (List.get_mem _ idx)
  have ne_goal {j : Fin 4} (hj : X.foot j ∈ segmentVerts T e) : X.foot j ≠ L.get idx := by
    intro he
    apply hfOff
    change L.get idx ∈ segmentVerts T e
    rwa [← he]
  have hfF : F.uses f := by
    rcases hSide with ⟨h, _⟩ | ⟨h, _⟩
    · exact face_uses_edge_of_two_feet T F f (ne_goal ha)
        (foot_mem 0) z_mem h hfOn
    · exact face_uses_edge_of_two_feet T F f (ne_goal hc)
        (foot_mem 2) z_mem h hfOn
  obtain ⟨u, t, hlen', hGet', hInterval'⟩ := exists_face_segment_interval T F f hfF
  let w := directedPath T (f, u)
  change w.length < n at hlen'
  let α := cycleOffset o (X.q 0)
  let β := cycleOffset o (X.q 1)
  let γ := cycleOffset o (X.q 2)
  let δ := cycleOffset t (X.q 3)
  let ζ := cycleOffset t idx
  have getα : X.foot 0 = p.getVert α := (congrArg L.get (cycleAdvance_offset o (X.q 0))).symm.trans
    (hGet α ((hInterval _).mp ha))
  have getβ : X.foot 1 = p.getVert β := (congrArg L.get (cycleAdvance_offset o (X.q 1))).symm.trans
    (hGet β ((hInterval _).mp hb))
  have getγ : X.foot 2 = p.getVert γ := (congrArg L.get (cycleAdvance_offset o (X.q 2))).symm.trans
    (hGet γ ((hInterval _).mp hc))
  have getδ : X.foot 3 = w.getVert δ := (congrArg L.get (cycleAdvance_offset t (X.q 3))).symm.trans
    (hGet' δ ((hInterval' _).mp hdE))
  have getζ : L.get idx = w.getVert ζ := (congrArg L.get (cycleAdvance_offset t idx)).symm.trans
    (hGet' ζ ((hInterval' _).mp hfOn))
  have hαβ : α < β := X.order (by decide)
  have hβγ : β < γ := X.order (by decide)
  have hγ : γ ≤ p.length := (hInterval _).mp hc
  have hδ : δ ≤ w.length := (hInterval' _).mp hdE
  have hζ : ζ ≤ w.length := (hInterval' _).mp hfOn
  have shared {j : Fin 4} (h₀ : X.foot j ∈ segmentVerts T e) (h₁ : X.foot j ∈ segmentVerts T f) :
      ∃ v, X.foot j = T.vertex v ∧ e.incidentTo v ∧ f.incidentTo v := by
    rcases end_of_common_segments T hfe.symm h₀ h₁ with hh | hh
    · exact ⟨e.start, hh, Or.inl rfl, (branch_on_edge T e.start f).mp (hh ▸ h₁)⟩
    · exact ⟨e.finish, hh, Or.inr rfl, (branch_on_edge T e.finish f).mp (hh ▸ h₁)⟩
  have origin_of_start {q : Fin n} {v : LadderVertex} (h : L.get q = T.vertex v)
      (hv : DirectedSegment.start (e, rev) = v) : q = o := by
    apply get_inj
    have he := hGet 0 (Nat.zero_le _)
    rw [cycleAdvance_zero, Walk.getVert_zero, hv] at he
    exact h.trans he.symm
  have origin_of_finish {q : Fin n} {v : LadderVertex} (h : L.get q = T.vertex v)
      (hv : DirectedSegment.finish (e, rev) = v) : q = cycleAdvance o p.length := by
    apply get_inj
    have he := (hGet p.length le_rfl).trans ((Walk.getVert_length p).trans (congrArg T.vertex hv))
    exact h.trans he.symm
  rcases hSide with ⟨hfa, hzd⟩ | ⟨hfc, hdz⟩
  · obtain ⟨v, hv, hev, hfv⟩ := shared ha hfa
    have hor := face_intervals_meet_orientation T F hfe.symm hev hfv rev u o t hGet hGet'
    have h := hor.resolve_left fun h => by
      have he := congrArg (cycleOffset o) (origin_of_finish hv h.1)
      rw [cycleOffset_advance o hlen] at he
      change α = p.length at he
      omega
    have hjoin : w.getVert w.length = p.getVert 0 := by
      rw [Walk.getVert_length, Walk.getVert_zero, h.1, h.2]
    obtain ⟨ht, _⟩ := face_intervals_align T F hfe u rev t o hGet' hGet hjoin hlen'
    have hα : α = 0 := by
      change cycleOffset o (X.q 0) = 0
      rw [origin_of_start hv h.2, hzero]
    have hback : cycleAdvance o (n - w.length) = t := by
      calc
        _ = cycleAdvance (cycleAdvance t w.length) (n - w.length) :=
          congrArg (fun k => cycleAdvance k (n - w.length)) ht.symm
        _ = t := by rw [cycleAdvance_add, Nat.add_sub_of_le hlen'.le, cycleAdvance_full_length]
    have before {j : Fin n} (hj : L.get j ∉ segmentVerts T e)
        (hbound : cycleOffset t j ≤ w.length) :
        cycleOffset t j < w.length ∧ cycleOffset o j = n - w.length + cycleOffset t j := by
      have hl : cycleOffset t j < w.length := by
        apply lt_of_le_of_ne hbound
        intro he
        have hj' := cycleAdvance_offset t j
        rw [he, ht] at hj'
        exact hj ((hInterval j).mpr (by rw [← hj', hzero]; omega))
      refine ⟨hl, ?_⟩
      have hk : cycleAdvance o (n - w.length + cycleOffset t j) = j := by
        rw [← cycleAdvance_add, hback, cycleAdvance_offset]
      exact (congrArg (cycleOffset o) hk).symm.trans
        (cycleOffset_advance o (show n - w.length + cycleOffset t j < n by omega))
    obtain ⟨_, hz'⟩ := before hfOff hζ
    obtain ⟨hδ', hd'⟩ := before hd hδ
    have hζδ : ζ < δ := by
      change cycleOffset o idx < cycleOffset o (X.q 3) at hzd
      omega
    let P : OffLadderPath T (w.getVert δ) (p.getVert β) := getδ ▸ getβ ▸ reverseAdjacentPath X.second
    have hP : P.walk.support = X.second.walk.support.reverse :=
      ((reverseAdjacentPath X.second).support_transport getδ getβ).trans (Walk.support_reverse _)
    exact run v hfv hev hfe u rev t o h.1 h.2 hGet' hGet hlen' hζδ hδ'
      (by omega) hβγ hγ P (Or.inr hP) (by rw [← getζ]; exact Or.inr (Or.inr rfl))
      (by rw [← hv]; simp) (by rw [← getγ]; simp)
  · obtain ⟨v, hv, hev, hfv⟩ := shared hc hfc
    have hor := face_intervals_meet_orientation T F hfe.symm hev hfv rev u o t hGet hGet'
    have h := hor.resolve_right fun h => by
      have he := congrArg (cycleOffset o) (origin_of_start hv h.2)
      rw [hzero] at he
      change γ = 0 at he
      omega
    have hjoin : p.getVert p.length = w.getVert 0 := by
      rw [Walk.getVert_length, Walk.getVert_zero, h.1, h.2]
    obtain ⟨ht, htot⟩ := face_intervals_align T F hfe.symm rev u o t hGet hGet' hjoin hlen
    have hγ' : γ = p.length := by
      change cycleOffset o (X.q 2) = p.length
      rw [origin_of_finish hv h.1, cycleOffset_advance o hlen]
    have shifted (j : Fin n) (hj : cycleOffset t j ≤ w.length) :
        cycleOffset o j = p.length + cycleOffset t j := by
      have hj' : cycleAdvance o (p.length + cycleOffset t j) = j := by
        rw [← cycleAdvance_add, ht, cycleAdvance_offset]
      exact (congrArg (cycleOffset o) hj').symm.trans
        (cycleOffset_advance o ((Nat.add_le_add_left hj _).trans_lt htot))
    have hδζ : δ < ζ := by
      have hd' := shifted (X.q 3) hδ
      have hz' := shifted idx hζ
      omega
    have hδ₀ : 0 < δ := by
      have hd' := shifted (X.q 3) hδ
      have hn : p.length < cycleOffset o (X.q 3) := lt_of_not_ge (fun h => hd ((hInterval _).mpr h))
      omega
    let P : OffLadderPath T (p.getVert β) (w.getVert δ) := getβ ▸ getδ ▸ X.second
    have hP : P.walk.support = X.second.walk.support := X.second.support_transport _ _
    exact run v hev hfv hfe.symm rev u o t h.1 h.2 hGet hGet' hlen hαβ
      (hβγ.trans_le hγ'.le) hδ₀ hδζ hζ P (Or.inl hP) (by rw [← getα]; simp)
      (by rw [← hv]; simp) (by rw [← getζ]; exact Or.inr (Or.inr rfl))

/-- Close the adjacent escape produced by the same-segment splice. -/
theorem hasK7Minor_of_sameSegment_adjacent_escape [Finite V] (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a)) (hcon : IsKConnected 6 G)
    (hS : S.carrier.verts ⊆ (range hubs)ᶜ) {F : LadderFace}
    {o : Fin (F.boundaryList (restrictLadder S hS)).length}
    (X : SameSegmentCyclicCross (restrictLadder S hS) F o)
    (A : FaceAllocation (restrictLadder S hS)) (hX : X.inPatch A) {e : LadderEdge}
    (E : SameSegmentAdjacentEscape X A e) (rev : Bool)
    (hGet : ∀ k ≤ (directedPath (restrictLadder S hS) (e, rev)).length,
      (F.boundaryList (restrictLadder S hS)).get (cycleAdvance o k) =
        (directedPath (restrictLadder S hS) (e, rev)).getVert k)
    (hInterval : ∀ k, (F.boundaryList (restrictLadder S hS)).get k ∈
      segmentVerts (restrictLadder S hS) e ↔ cycleOffset o k ≤
        (directedPath (restrictLadder S hS) (e, rev)).length)
    (ha : X.foot 0 ∈ segmentVerts (restrictLadder S hS) e)
    (hb : X.foot 1 ∈ segmentVerts (restrictLadder S hS) e)
    (hc : X.foot 2 ∈ segmentVerts (restrictLadder S hS) e)
    (hd : X.foot 3 ∉ segmentVerts (restrictLadder S hS) e) : HasK7Minor G := by
  let T := restrictLadder S hS
  let L := F.boundaryList T
  let n := L.length
  have run {g j : LadderEdge} (v : LadderVertex) (hg : g.incidentTo v) (hj : j.incidentTo v)
      (hgJ : g ≠ j) (b₀ b₁ : Bool) (o₀ o₁ : Fin n)
      (hgV : DirectedSegment.finish (g, b₀) = v) (hjV : DirectedSegment.start (j, b₁) = v)
      (hG : ∀ k ≤ (directedPath T (g, b₀)).length,
        L.get (cycleAdvance o₀ k) = (directedPath T (g, b₀)).getVert k)
      (hJ : ∀ k ≤ (directedPath T (j, b₁)).length,
        L.get (cycleAdvance o₁ k) = (directedPath T (j, b₁)).getVert k)
      (hgLen : (directedPath T (g, b₀)).length < n)
      {a b d z : ℕ}
      (hab : a < b) (hb' : b < (directedPath T (g, b₀)).length)
      (hd' : 0 < d) (hdz : d < z) (hz' : z ≤ (directedPath T (j, b₁)).length)
      (Q : OffLadderPath T ((directedPath T (g, b₀)).getVert b) ((directedPath T (j, b₁)).getVert d))
      (hQ : Q.walk.support = X.second.walk.support ∨ Q.walk.support = X.second.walk.support.reverse)
      (hD₀ : (directedPath T (g, b₀)).getVert a ∈ ({X.foot 0, X.foot 2, L.get E.index} : Set ↥(range hubs)ᶜ))
      (hDv : T.vertex v ∈ ({X.foot 0, X.foot 2, L.get E.index} : Set ↥(range hubs)ᶜ))
      (hD₁ : (directedPath T (j, b₁)).getVert z ∈ ({X.foot 0, X.foot 2, L.get E.index} : Set ↥(range hubs)ᶜ)) :
      HasK7Minor G := by
    have attach (x : ↥(range hubs)ᶜ) (hx : x ∈ ({X.foot 0, X.foot 2, L.get E.index} : Set _)) :
        x ∈ componentAttachments T E.component := by
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact E.first_start_attaches
      · exact E.first_end_attaches
      · exact E.foot_attaches
    let s := v.1
    let i := v.2 - 1
    have hv : (s, i + 1) = v := by dsimp only [s, i]; rw [sub_add_cancel]
    obtain ⟨σ, hs₀, hs₁⟩ := exists_arm_permutation s i (hv.symm ▸ hg) (hv.symm ▸ hj) hgJ
    have hsub : {x | x ∈ Q.walk.support} ⊆ {x | x ∈ X.second.walk.support} := by
      rcases hQ with hQ | hQ
      · exact fun _ h => hQ ▸ h
      · exact fun _ h => List.mem_reverse.mp (hQ ▸ h)
    have hbEq : (directedPath T ((starEdgeAt s i (σ 0)).val, b₀)).getVert b =
        (directedPath T (g, b₀)).getVert b := by rw [hs₀]
    have hdEq : (directedPath T ((starEdgeAt s i (σ 1)).val, b₁)).getVert d =
        (directedPath T (j, b₁)).getVert d := by rw [hs₁]
    let P : OffLadderPath T ((directedPath T ((starEdgeAt s i (σ 0)).val, b₀)).getVert b)
        ((directedPath T ((starEdgeAt s i (σ 1)).val, b₁)).getVert d) :=
      hbEq.symm ▸ hdEq.symm ▸ Q
    have hP : P.walk.support = Q.walk.support := Q.support_transport _ _
    refine hasK7Minor_of_oriented_adjacent_exception_off_hubs M hM hcon hS s i σ b₀ b₁ o₀ o₁
      (by rw [hs₀, hv]; exact hgV) (by rw [hs₁, hv]; exact hjV)
      (by rw [hs₀]; exact hG) (by rw [hs₁]; exact hJ) (by rw [hs₀]; exact hgLen)
      hab (by rw [hs₀]; exact hb') hd' hdz (by rw [hs₁]; exact hz') P A
      (fun _ h => hX.2 (hsub (hP ▸ h))) E.component E.component_face ?_ ?_ ?_ ?_
    · exact E.second_avoids_component.mono_right (fun _ h => hsub (hP ▸ h))
    · rw [hs₀]
      exact attach _ hD₀
    · rw [hv]
      exact attach _ hDv
    · rw [hs₁]
      exact attach _ hD₁
  exact sameSegment_adjacent_geometry hS X E.index E.distinct E.goal_on E.goal_off E.side
    rev hGet hInterval ha hb hc hd run

/-- The adjacent same-segment departure also yields a minor when
its two disjoint cores lie in one allocated component. -/
theorem hasK7Minor_of_sameSegment_adjacent_departure [Finite V] (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a)) (hcon : IsKConnected 6 G)
    (hS : S.carrier.verts ⊆ (range hubs)ᶜ) {F : LadderFace}
    {o : Fin (F.boundaryList (restrictLadder S hS)).length}
    (X : SameSegmentCyclicCross (restrictLadder S hS) F o)
    {e f : LadderEdge} (idx : Fin (F.boundaryList (restrictLadder S hS)).length)
    (hfe : f ≠ e)
    (hfOn : (F.boundaryList (restrictLadder S hS)).get idx ∈ segmentVerts (restrictLadder S hS) f)
    (hfOff : (F.boundaryList (restrictLadder S hS)).get idx ∉ segmentVerts (restrictLadder S hS) e)
    (hSide : (X.foot 0 ∈ segmentVerts (restrictLadder S hS) f ∧ cycleOffset o idx < cycleOffset o (X.q 3)) ∨
      (X.foot 2 ∈ segmentVerts (restrictLadder S hS) f ∧ cycleOffset o (X.q 3) < cycleOffset o idx))
    (rev : Bool)
    (hGet : ∀ k ≤ (directedPath (restrictLadder S hS) (e, rev)).length,
      (F.boundaryList (restrictLadder S hS)).get (cycleAdvance o k) =
        (directedPath (restrictLadder S hS) (e, rev)).getVert k)
    (hInterval : ∀ k, (F.boundaryList (restrictLadder S hS)).get k ∈
      segmentVerts (restrictLadder S hS) e ↔ cycleOffset o k ≤
        (directedPath (restrictLadder S hS) (e, rev)).length)
    (ha : X.foot 0 ∈ segmentVerts (restrictLadder S hS) e)
    (hb : X.foot 1 ∈ segmentVerts (restrictLadder S hS) e)
    (hc : X.foot 2 ∈ segmentVerts (restrictLadder S hS) e)
    (hd : X.foot 3 ∉ segmentVerts (restrictLadder S hS) e)
    (A : FaceAllocation (restrictLadder S hS)) (hPatch : X.inPatch A)
    (C : LadderComponent (restrictLadder S hS)) (hC : A.componentFace C = F)
    (D₀ : Set ↥(range hubs)ᶜ) (hDConn : ((delete G (range hubs)).induce D₀).Connected)
    (hD₀C : D₀ ⊆ componentVerts C)
    (hD₀Q : Disjoint D₀ {x | x ∈ X.second.walk.support})
    (hL : ∃ x ∈ D₀, (delete G (range hubs)).Adj (X.foot 0) x)
    (hR : ∃ x ∈ D₀, (delete G (range hubs)).Adj (X.foot 2) x)
    (hN : ∃ x ∈ D₀, (delete G (range hubs)).Adj ((F.boundaryList (restrictLadder S hS)).get idx) x) :
    HasK7Minor G := by
  classical
  let T := restrictLadder S hS
  let L := F.boundaryList T
  let n := L.length
  have run {g j : LadderEdge} (v : LadderVertex) (hg : g.incidentTo v) (hj : j.incidentTo v)
      (hgJ : g ≠ j) (b₀ b₁ : Bool) (o₀ o₁ : Fin n)
      (hgV : DirectedSegment.finish (g, b₀) = v) (hjV : DirectedSegment.start (j, b₁) = v)
      (hG : ∀ k ≤ (directedPath T (g, b₀)).length,
        L.get (cycleAdvance o₀ k) = (directedPath T (g, b₀)).getVert k)
      (hJ : ∀ k ≤ (directedPath T (j, b₁)).length,
        L.get (cycleAdvance o₁ k) = (directedPath T (j, b₁)).getVert k)
      (hgLen : (directedPath T (g, b₀)).length < n)
      {a b d z : ℕ}
      (hab : a < b) (hb' : b < (directedPath T (g, b₀)).length)
      (hd' : 0 < d) (hdz : d < z) (hz' : z ≤ (directedPath T (j, b₁)).length)
      (Q : OffLadderPath T ((directedPath T (g, b₀)).getVert b) ((directedPath T (j, b₁)).getVert d))
      (hQ : Q.walk.support = X.second.walk.support ∨ Q.walk.support = X.second.walk.support.reverse)
      (hD₀ : (directedPath T (g, b₀)).getVert a ∈ ({X.foot 0, X.foot 2, L.get idx} : Set ↥(range hubs)ᶜ))
      (hDv : T.vertex v ∈ ({X.foot 0, X.foot 2, L.get idx} : Set ↥(range hubs)ᶜ))
      (hD₁ : (directedPath T (j, b₁)).getVert z ∈ ({X.foot 0, X.foot 2, L.get idx} : Set ↥(range hubs)ᶜ)) :
      HasK7Minor G := by
    let s := v.1
    let i := v.2 - 1
    have hv : (s, i + 1) = v := by dsimp only [s, i]; rw [sub_add_cancel]
    obtain ⟨σ, hs₀, hs₁⟩ := exists_arm_permutation s i (hv.symm ▸ hg) (hv.symm ▸ hj) hgJ
    have hsub : {x | x ∈ Q.walk.support} ⊆ {x | x ∈ X.second.walk.support} := by
      rcases hQ with hQ | hQ
      · exact fun _ h => hQ ▸ h
      · exact fun _ h => List.mem_reverse.mp (hQ ▸ h)
    have hbEq : (directedPath T ((starEdgeAt s i (σ 0)).val, b₀)).getVert b =
        (directedPath T (g, b₀)).getVert b := by rw [hs₀]
    have hdEq : (directedPath T ((starEdgeAt s i (σ 1)).val, b₁)).getVert d =
        (directedPath T (j, b₁)).getVert d := by rw [hs₁]
    let P : OffLadderPath T ((directedPath T ((starEdgeAt s i (σ 0)).val, b₀)).getVert b)
        ((directedPath T ((starEdgeAt s i (σ 1)).val, b₁)).getVert d) :=
      hbEq.symm ▸ hdEq.symm ▸ Q
    have hP : P.walk.support = Q.walk.support := Q.support_transport _ _
    have touch {x : ↥(range hubs)ᶜ} (hx : x ∈ ({X.foot 0, X.foot 2, L.get idx} : Set _)) :
        ∃ y ∈ D₀, (delete G (range hubs)).Adj x y := by
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hL
      · exact hR
      · exact hN
    have hD₀P : Disjoint D₀ {x | x ∈ P.walk.support} :=
      hD₀Q.mono_right (fun _ h => hsub (hP ▸ h))
    by_cases hcQ : walkInterior P.walk ⊆ componentVerts C
    · refine hasK7Minor_of_oriented_adjacent_shared_exception_off_hubs M hM hcon hS s i σ b₀ b₁ o₀ o₁
        (by rw [hs₀, hv]; exact hgV) (by rw [hs₁, hv]; exact hjV)
        (by rw [hs₀]; exact hG) (by rw [hs₁]; exact hJ) (by rw [hs₀]; exact hgLen)
        hab (by rw [hs₀]; exact hb') hd' hdz (by rw [hs₁]; exact hz') P A C hC
        D₀ hDConn hD₀C hD₀P hcQ ?_ ?_ ?_
      · rw [hs₀]
        exact touch hD₀
      · rw [hv]
        exact touch hDv
      · rw [hs₁]
        exact touch hD₁
    · obtain ⟨x, hx, hxC⟩ := Set.not_subset.mp hcQ
      obtain ⟨k, hk, hk'⟩ := Walk.mem_support_iff_exists_getVert.mp hx.1
      have hk₀ : k ≠ 0 := fun h => hx.2.1 (hk.symm.trans (h.symm ▸ P.walk.getVert_zero))
      have hk₁ : k ≠ P.walk.length := fun h => hx.2.2 (hk.symm.trans (h.symm ▸ P.walk.getVert_length))
      have hlong : 1 < P.walk.length := by omega
      obtain ⟨K, hK, _, _⟩ := path_interior_component P hlong
      have hKC : K ≠ C := fun h => hxC (h ▸ hK hx)
      have hCP : Disjoint (componentVerts C) {x | x ∈ P.walk.support} := by
        apply Set.disjoint_left.mpr
        intro y hy hy'
        by_cases hstart : y = (directedPath T ((starEdgeAt s i (σ 0)).val, b₀)).getVert b
        · exact componentVerts_outside C hy (hstart.symm ▸ P.start_mem)
        · by_cases hend : y = (directedPath T ((starEdgeAt s i (σ 1)).val, b₁)).getVert d
          · exact componentVerts_outside C hy (hend.symm ▸ P.end_mem)
          · exact hKC (component_eq_of_mem (hK ⟨hy', hstart, hend⟩) hy)
      have attachment {x : ↥(range hubs)ᶜ} (hx : x ∈ ({X.foot 0, X.foot 2, L.get idx} : Set _))
          (hxS : x ∈ T.carrier.verts) : x ∈ componentAttachments T C := by
        obtain ⟨y, hy, hxy⟩ := touch hx
        exact ⟨hxS, y, hD₀C hy, hxy⟩
      refine hasK7Minor_of_oriented_adjacent_exception_off_hubs M hM hcon hS s i σ b₀ b₁ o₀ o₁
        (by rw [hs₀, hv]; exact hgV) (by rw [hs₁, hv]; exact hjV)
        (by rw [hs₀]; exact hG) (by rw [hs₁]; exact hJ) (by rw [hs₀]; exact hgLen)
        hab (by rw [hs₀]; exact hb') hd' hdz (by rw [hs₁]; exact hz') P A
        (fun _ h => hPatch.2 (hsub (hP ▸ h))) C hC hCP ?_ ?_ ?_
      · rw [hs₀]
        exact attachment hD₀ (segment_subset T g (directedPath_getVert_mem_segment T (g, b₀) a))
      · rw [hv]
        exact attachment hDv (branch_mem_carrier T v)
      · rw [hs₁]
        exact attachment hD₁ (segment_subset T j (directedPath_getVert_mem_segment T (j, b₁) z))
  exact sameSegment_adjacent_geometry hS X idx hfe hfOn hfOff hSide rev hGet hInterval ha hb hc hd run

end Paper2.ExtNT2016
