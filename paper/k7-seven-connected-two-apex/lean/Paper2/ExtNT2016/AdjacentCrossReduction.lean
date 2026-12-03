module

public import Paper2.ExtNT2016.AdjacentFreeCross
public import Paper2.ExtNT2016.AdjacentIntervalOrientation
public import Paper2.ExtNT2016.AdjacentPatchBridge
public import Paper2.ExtNT2016.AdjacentStarSeed
public import Paper2.ExtNT2016.StarLocalEscape

/-! The obstruction from a weakly free cross on two adjacent segments. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

private theorem directedPath_interior (S : LadderSubdivision G) (d : DirectedSegment)
    {k : ℕ} (hk₀ : 0 < k) (hk₁ : k < (directedPath S d).length) :
    (directedPath S d).getVert k ∈ S.interior d.1 := by
  obtain ⟨e, r⟩ := d
  cases r
  · change (S.path e).getVert k ∈ S.interior e
    exact ⟨(S.path e).getVert_mem_support _,
      fun h => hk₀.ne' (((S.isPath e).getVert_eq_start_iff hk₁.le).mp h),
      fun h => hk₁.ne (((S.isPath e).getVert_eq_end_iff hk₁.le).mp h)⟩
  · change k < (S.path e).reverse.length at hk₁
    change (S.path e).reverse.getVert k ∈ S.interior e
    rw [Walk.getVert_reverse]
    have hk : k < (S.path e).length := (Walk.length_reverse _ ▸ hk₁)
    have h₀ : (S.path e).length - k ≠ 0 := by omega
    have h₁ : (S.path e).length - k ≠ (S.path e).length := by omega
    exact ⟨(S.path e).getVert_mem_support _,
      fun h => h₀ (((S.isPath e).getVert_eq_start_iff (Nat.sub_le ..)).mp h),
      fun h => h₁ (((S.isPath e).getVert_eq_end_iff (Nat.sub_le ..)).mp h)⟩

/-- A weakly free cross on consecutive directed intervals of a ladder
face yields a seven-clique minor. The patch alternatives give either
two local paths or an attachment of a participating component on the
same face beyond the three incident segments. -/
theorem hasK7Minor_of_adjacent_cross_intervals [Finite V] (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a)) (hcon : IsKConnected 6 G)
    (s : Fin 2) (i : Fin 104) (σ : Fin 3 ≃ Fin 3) {F : LadderFace}
    (q : Fin 4 → Fin (F.boundaryList S).length) (hq : StrictMono q)
    (A : AdjacentCrossPaths S hubs (fun j => (F.boundaryList S).get (q j)))
    (hsep : ∀ d (j : Fin 4), ¬ ((F.boundaryList S).get (q j) ∈ segmentVerts S d ∧
      (F.boundaryList S).get (q (j + 2)) ∈ segmentVerts S d))
    (hcov : ∀ j, (F.boundaryList S).get (q j) ∈
      segmentVerts S (starEdgeAt s i (σ 0)).val ∪ segmentVerts S (starEdgeAt s i (σ 1)).val)
    (r u : Bool) (o t : Fin (F.boundaryList S).length)
    (hfinish : DirectedSegment.finish ((starEdgeAt s i (σ 0)).val, r) = (s, i + 1))
    (hstart : DirectedSegment.start ((starEdgeAt s i (σ 1)).val, u) = (s, i + 1))
    (h₀ : ∀ k ≤ (directedPath S ((starEdgeAt s i (σ 0)).val, r)).length,
      (F.boundaryList S).get (cycleAdvance o k) =
        (directedPath S ((starEdgeAt s i (σ 0)).val, r)).getVert k)
    (h₁ : ∀ k ≤ (directedPath S ((starEdgeAt s i (σ 1)).val, u)).length,
      (F.boundaryList S).get (cycleAdvance t k) =
        (directedPath S ((starEdgeAt s i (σ 1)).val, u)).getVert k)
    (hlen : (directedPath S ((starEdgeAt s i (σ 0)).val, r)).length < (F.boundaryList S).length)
    (hleft : ∀ j, (F.boundaryList S).get j ∈ segmentVerts S (starEdgeAt s i (σ 0)).val ↔
      cycleOffset o j ≤ (directedPath S ((starEdgeAt s i (σ 0)).val, r)).length)
    (hregion : (walkInterior A.first.walk ⊆ localExterior S hubs (s, i + 1) ∧
        walkInterior A.second.walk ⊆ localExterior S hubs (s, i + 1)) ∨
      ∃ y ∈ F.boundary S, y ∉ starVertices S (s, i + 1) ∧
        ∃ D : Set V, D ⊆ (S.carrier.verts ∪ range hubs)ᶜ ∧
          (G.induce D).Connected ∧ (∃ x ∈ D, G.Adj y x) ∧
            ∃ z ∈ D, z ∈ A.first.walk.support ∨ z ∈ A.second.walk.support) :
    HasK7Minor G := by
  classical
  let v : LadderVertex := (s, i + 1)
  let E := starEdgeAt s i (σ 0)
  let J := starEdgeAt s i (σ 1)
  let p := directedPath S (E.val, r)
  let w := directedPath S (J.val, u)
  have hσ : σ 0 ≠ σ 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (σ.injective h)
  have hEJ : E.val ≠ J.val := fun h => hσ ((starEdgeAt s i).injective (Subtype.ext h))
  have hpv : p.getVert p.length = S.vertex v := (Walk.getVert_length p).trans (congrArg S.vertex hfinish)
  have hwv : w.getVert 0 = S.vertex v := (Walk.getVert_zero w).trans (congrArg S.vertex hstart)
  obtain ⟨ht, htotal⟩ := face_intervals_align S F hEJ r u o t h₀ h₁ (hpv.trans hwv.symm) hlen
  have hvF : S.vertex v ∈ F.boundary S := (F.mem_boundaryList S _).mp
    ((h₀ _ le_rfl).trans hpv ▸ List.get_mem _ (cycleAdvance o p.length))
  obtain ⟨k, hk⟩ := exists_rotate_to_cycleOffset_increasing o q hq
  let l (j : Fin 4) := q (j + k)
  let x (j : Fin 4) := (F.boundaryList S).get (l j)
  let a (j : Fin 4) := cycleOffset o (l j)
  have ha : StrictMono a := hk
  obtain ⟨C, hUnion⟩ := rotate_cross_paths A k
  have hE (j : Fin 4) : x j ∈ segmentVerts S E.val ↔ a j ≤ p.length := hleft (l j)
  have hJ (j : Fin 4) : x j ∈ segmentVerts S J.val ↔
      p.length ≤ a j ∧ a j ≤ p.length + w.length :=
    face_second_interval_iff S F J.val u o t (l j) p.length ht htotal h₁
  have hAll (j : Fin 4) : a j ≤ p.length + w.length :=
    (hcov (j + k)).elim (fun h => ((hE j).mp h).trans (Nat.le_add_right ..)) (fun h => ((hJ j).mp h).2)
  have hsep' (d : LadderEdge) (j : Fin 4) :
      ¬ (x j ∈ segmentVerts S d ∧ x (j + 2) ∈ segmentVerts S d) := by
    change ¬ ((F.boundaryList S).get (q (j + k)) ∈ segmentVerts S d ∧
      (F.boundaryList S).get (q (j + 2 + k)) ∈ segmentVerts S d)
    simpa only [add_assoc, add_comm (2 : Fin 4) k] using hsep d (j + k)
  have ha₀₁ : a 0 < a 1 := ha (by decide)
  have ha₁₂ : a 1 < a 2 := ha (by decide)
  have ha₂₃ : a 2 < a 3 := ha (by decide)
  have ha₁ : a 1 < p.length := by
    by_contra! h
    exact hsep' J.val 1 ⟨(hJ 1).mpr ⟨h, hAll 1⟩, (hJ 3).mpr ⟨by omega, hAll 3⟩⟩
  have ha₂ : p.length < a 2 := by
    by_contra! h
    exact hsep' E.val 0 ⟨(hE 0).mpr (by omega), (hE 2).mpr h⟩
  have hOuter : a 3 - p.length ≤ w.length := by
    have := hAll 3
    omega
  have hInner : a 2 - p.length < w.length := by omega
  have getE (j : Fin 4) (hj : a j ≤ p.length) : x j = p.getVert (a j) := by
    change (F.boundaryList S).get (l j) = p.getVert (a j)
    exact cycleAdvance_offset o (l j) ▸ h₀ (a j) hj
  have getJ (j : Fin 4) (hj : p.length ≤ a j) : x j = w.getVert (a j - p.length) := by
    have hbound := hAll j
    have he : cycleAdvance t (a j - p.length) = l j := by
      rw [← ht, cycleAdvance_add, Nat.add_sub_of_le hj]
      exact cycleAdvance_offset o (l j)
    change (F.boundaryList S).get (l j) = w.getVert (a j - p.length)
    rw [← he]
    exact h₁ (a j - p.length) (show a j - p.length ≤ w.length by omega)
  have hx₀ := getE 0 (by omega)
  have hx₁ := getE 1 ha₁.le
  have hx₂ := getJ 2 ha₂.le
  have hx₃ := getJ 3 (by omega)
  obtain ⟨hle, hgetE⟩ := oldArm_getVert_of_finish (S := S) E r hfinish
  obtain ⟨hlj, hgetJ⟩ := oldArm_getVert_of_start (S := S) J u hstart
  have hrv₀ : (starArmAt S s i (σ 0)).getVert (p.length - a 0) = x 0 :=
    (hgetE (a 0) (ha₀₁.le.trans ha₁.le)).trans hx₀.symm
  have hrv₁ : (starArmAt S s i (σ 0)).getVert (p.length - a 1) = x 1 :=
    (hgetE _ ha₁.le).trans hx₁.symm
  have hrv₂ : (starArmAt S s i (σ 1)).getVert (a 2 - p.length) = x 2 :=
    (hgetJ _).trans hx₂.symm
  have hrv₃ : (starArmAt S s i (σ 1)).getVert (a 3 - p.length) = x 3 :=
    (hgetJ _).trans hx₃.symm
  have hva : x 0 ≠ S.vertex v := fun h => by
    have hlim : p.length - a 0 ≤ (starArmAt S s i (σ 0)).length := by
      change p.length - a 0 ≤ (LadderStarArms.oldArm S E).length
      exact hle.symm ▸ Nat.sub_le ..
    have hh := ((starArmAt_path S s i (σ 0)).getVert_eq_start_iff hlim).mp (hrv₀.trans h)
    omega
  have hvd : x 3 ≠ S.vertex v := fun h => by
    have hlim : a 3 - p.length ≤ (starArmAt S s i (σ 1)).length := by
      change a 3 - p.length ≤ (LadderStarArms.oldArm S J).length
      rw [hlj]
      exact hOuter
    have hh := ((starArmAt_path S s i (σ 1)).getVert_eq_start_iff hlim).mp (hrv₃.trans h)
    omega
  let Q := reverseAdjacentPath C.first
  have hQ := reverseAdjacentPath_support C.first
  have hQmem (z : V) : z ∈ Q.walk.support ↔ z ∈ C.first.walk.support := Set.ext_iff.mp hQ z
  have hCQ : Disjoint {z | z ∈ C.second.walk.support} {z | z ∈ Q.walk.support} :=
    hQ.symm ▸ C.disjoint.symm
  have hQZ : ∀ z ∈ Q.walk.support, z ∉ range hubs := fun z hz => C.first_off z ((hQmem z).mp hz)
  rcases hregion with ⟨hA₀, hA₁⟩ | ⟨y, hy, hyOut, D, hD, hcD, hDy, z, hz, hzA⟩
  · let W := starArmAt S s i
    let n (j : Fin 3) := if j = σ 0 then p.length - a 0 else if j = σ 1 then a 3 - p.length else 0
    have hn (j : Fin 3) : n j ≤ (W j).length := by
      by_cases hj : j = σ 0
      · subst j
        change n (σ 0) ≤ (LadderStarArms.oldArm S E).length
        simpa only [n, ite_eq_left rfl, hle] using Nat.sub_le p.length (a 0)
      · by_cases hj' : j = σ 1
        · subst j
          change n (σ 1) ≤ (LadderStarArms.oldArm S J).length
          simpa only [n, ite_eq_right hj, hlj, ite_true] using hOuter
        · simp [n, hj, hj']
    let rank (j : Fin 3) : Fin ((W j).length + 1) := ⟨n j, Nat.lt_succ_of_le (hn j)⟩
    have rank₀ : (rank (σ 0)).val = p.length - a 0 := by simp [rank, n]
    have rank₁ : (rank (σ 1)).val = a 3 - p.length := by simp [rank, n, hσ.symm]
    have rank₂ : (rank (σ 2)).val = 0 := by
      have ne₀ : σ 2 ≠ σ 0 := fun h => (by decide : (2 : Fin 3) ≠ 0) (σ.injective h)
      have ne₁ : σ 2 ≠ σ 1 := fun h => (by decide : (2 : Fin 3) ≠ 1) (σ.injective h)
      simp [rank, n, ne₀, ne₁]
    have hf₀ : (W (σ 0)).getVert (rank (σ 0)).val = x 0 := rank₀.symm ▸ hrv₀
    have hf₁ : (W (σ 1)).getVert (rank (σ 1)).val = x 3 := rank₁.symm ▸ hrv₃
    let P' : OffLadderPath S ((W (σ 0)).getVert (p.length - a 1))
        ((W (σ 1)).getVert (rank (σ 1)).val) := hrv₁.symm ▸ hf₁.symm ▸ C.second
    let Q' : OffLadderPath S ((W (σ 1)).getVert (a 2 - p.length))
        ((W (σ 0)).getVert (rank (σ 0)).val) := hrv₂.symm ▸ hf₀.symm ▸ Q
    have hP' : P'.walk.support = C.second.walk.support := C.second.support_transport _ _
    have hQ' : Q'.walk.support = Q.walk.support := Q.support_transport _ _
    have local_of_mem {z : V} (hz : z ∉ S.carrier.verts)
        (hm : z ∈ C.first.walk.support ∨ z ∈ C.second.walk.support) :
        z ∈ localExterior S hubs v := by
      have hm' : z ∈ {z | z ∈ A.first.walk.support} ∪ {z | z ∈ A.second.walk.support} :=
        hUnion ▸ (show z ∈ {z | z ∈ C.first.walk.support} ∪ {z | z ∈ C.second.walk.support} from hm)
      rcases hm' with h | h
      · exact hA₀ ⟨h, fun he => hz (he.symm ▸ A.first.start_mem), fun he => hz (he.symm ▸ A.first.end_mem)⟩
      · exact hA₁ ⟨h, fun he => hz (he.symm ▸ A.second.start_mem), fun he => hz (he.symm ▸ A.second.end_mem)⟩
    refine hasK7Minor_of_local_tripod_cores M hM hcon s i ⟨rank, ?_⟩
    apply exists_adjacent_cross_star_seed s i σ rank rank₂ (by omega) (by rw [rank₀]; omega)
      (by omega) (by rw [rank₁]; omega) P' Q'
    · exact Set.disjoint_left.mpr fun z hz hz' => Set.disjoint_left.mp hCQ (hP' ▸ hz) (hQ' ▸ hz')
    · intro z hz
      exact local_of_mem (P'.internal_off z hz.1 hz.2.1 hz.2.2) (Or.inr (hP' ▸ hz.1))
    · intro z hz
      exact local_of_mem (Q'.internal_off z hz.1 hz.2.1 hz.2.2) (Or.inl ((hQmem z).mp (hQ' ▸ hz.1)))
  · obtain ⟨ix, hix, hlabels⟩ := exists_face_ordered_two_segment_feet S F hEJ r u o t h₀ h₁
      (hpv.trans hwv.symm) hlen ha₀₁ ha₁
      (show a 2 - p.length < a 3 - p.length by omega) hOuter hy
      (fun h => hyOut ⟨E.val, E.property, h⟩) (fun h => hyOut ⟨J.val, J.property, h⟩)
    have g₀ : (F.boundaryList S).get (ix 0) = x 0 := (hlabels 0).trans hx₀.symm
    have g₁ : (F.boundaryList S).get (ix 1) = x 1 := (hlabels 1).trans hx₁.symm
    have g₂ : (F.boundaryList S).get (ix 2) = x 2 := (hlabels 2).trans hx₂.symm
    have g₃ : (F.boundaryList S).get (ix 3) = x 3 := (hlabels 3).trans hx₃.symm
    have g₄ : (F.boundaryList S).get (ix 4) = y := hlabels 4
    let P' : OffLadderPath S ((F.boundaryList S).get (ix 2)) ((F.boundaryList S).get (ix 0)) :=
      g₂.symm ▸ g₀.symm ▸ Q
    let Q' : OffLadderPath S ((F.boundaryList S).get (ix 1)) ((F.boundaryList S).get (ix 3)) :=
      g₁.symm ▸ g₃.symm ▸ C.second
    have hP' : P'.walk.support = Q.walk.support := Q.support_transport _ _
    have hQ' : Q'.walk.support = C.second.walk.support := C.second.support_transport _ _
    let B := RetainedVanes.ofCast M (fun j : nonincidentMarks v =>
      Classical.choice (exists_vaneBag M j.val))
    apply hasK7Minor_of_adjacent_cross_exterior_attachment v B hvF o ix hix P' Q'
      (e := E.val) (f := J.val) (D := D)
    · exact Set.disjoint_left.mpr fun _ hz hz' => Set.disjoint_left.mp hCQ (hQ' ▸ hz') (hP' ▸ hz)
    · exact fun z hz => hQZ z (hP' ▸ hz)
    · exact fun z hz => C.second_off z (hQ' ▸ hz)
    · exact E.property
    · exact J.property
    · exact hEJ
    · rw [g₀, hx₀]
      exact directedPath_getVert_mem_segment S (E.val, r) _
    · rw [g₁, hx₁]
      exact directedPath_interior S (E.val, r) (by omega) ha₁
    · rw [g₂, hx₂]
      exact directedPath_interior S (J.val, u) (show 0 < a 2 - p.length by omega) hInner
    · rw [g₃, hx₃]
      exact directedPath_getVert_mem_segment S (J.val, u) _
    · exact g₀.symm ▸ hva
    · exact g₃.symm ▸ hvd
    · exact g₄.symm ▸ hyOut
    · exact hD
    · exact hcD
    · exact g₄.symm ▸ hDy
    · have h : z ∈ {z | z ∈ C.first.walk.support} ∪ {z | z ∈ C.second.walk.support} :=
        hUnion.symm ▸ (show z ∈ {z | z ∈ A.first.walk.support} ∪ {z | z ∈ A.second.walk.support} from hzA)
      exact ⟨z, hz, h.imp (fun hp => hP'.symm ▸ (hQmem z).mpr hp) (fun hq => hQ'.symm ▸ hq)⟩

private theorem exists_arm_permutation (s : Fin 2) (i : Fin 104)
    {e f : LadderEdge} (he : e.incidentTo (s, i + 1)) (hf : f.incidentTo (s, i + 1)) (hef : e ≠ f) :
    ∃ σ : Fin 3 ≃ Fin 3, (starEdgeAt s i (σ 0)).val = e ∧ (starEdgeAt s i (σ 1)).val = f := by
  let E := starEdgeAt s i
  let a := E.symm ⟨e, he⟩
  let b := E.symm ⟨f, hf⟩
  have hab : a ≠ b := fun h => hef (congrArg Subtype.val (E.symm.injective h))
  let c := Equiv.swap (0 : Fin 3) a b
  have hc : 0 ≠ c := by
    intro h
    apply hab ((Equiv.swap 0 a).injective ?_)
    rw [Equiv.swap_apply_right]
    exact h
  let σ := (Equiv.swap 1 c).trans (Equiv.swap 0 a)
  have h₀ : σ 0 = a := by
    change Equiv.swap 0 a (Equiv.swap 1 c 0) = a
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) hc, Equiv.swap_apply_left]
  have h₁ : σ 1 = b := by
    change Equiv.swap 0 a (Equiv.swap 1 c 1) = b
    rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_self 0 a b
  exact ⟨σ, (congrArg (fun j => (E j).val) h₀).trans (congrArg Subtype.val (E.apply_symm_apply ⟨e, he⟩)),
    (congrArg (fun j => (E j).val) h₁).trans (congrArg Subtype.val (E.apply_symm_apply ⟨f, hf⟩))⟩

/-- A weakly free cross confined to two incident segments of its
allocated patch yields a seven-clique minor. -/
theorem hasK7Minor_of_adjacent_patch_cross [Finite V] (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a)) (hcon : IsKConnected 6 G)
    (hS : S.carrier.verts ⊆ (range hubs)ᶜ) {F : LadderFace}
    (A : FaceAllocation (restrictLadder S hS)) (X : LadderCross (restrictLadder S hS) F)
    (hP : ∀ z ∈ X.first.walk.support, z ∈ A.patchVerts F)
    (hQ : ∀ z ∈ X.second.walk.support, z ∈ A.patchVerts F)
    (hsep : ∀ d (j : Fin 4), ¬ ((F.boundaryList (restrictLadder S hS)).get (X.q j) ∈
      segmentVerts (restrictLadder S hS) d ∧ (F.boundaryList (restrictLadder S hS)).get (X.q (j + 2)) ∈
      segmentVerts (restrictLadder S hS) d))
    (s : Fin 2) (i : Fin 104) {e f : LadderEdge}
    (hef : e ≠ f) (he : e.incidentTo (s, i + 1)) (hf : f.incidentTo (s, i + 1))
    (heF : F.uses e) (hfF : F.uses f)
    (hcov : ∀ j, (F.boundaryList (restrictLadder S hS)).get (X.q j) ∈
      segmentVerts (restrictLadder S hS) e ∪ segmentVerts (restrictLadder S hS) f) : HasK7Minor G := by
  classical
  let T := restrictLadder S hS
  let L := F.boundaryList T
  let R := F.boundaryList S
  have hmap : L.map Subtype.val = R := restrictLadder_boundaryList S hS F
  have hlen : L.length = R.length := by simpa only [List.length_map] using congrArg List.length hmap
  let q (j : Fin 4) : Fin R.length := Fin.cast hlen (X.q j)
  have hq : StrictMono q := fun _ _ h => X.order h
  have hget (j : Fin 4) : (L.get (X.q j)).val = R.get (q j) := by
    have heq := congrArg (fun l : List V => l[(X.q j).val]?) hmap
    change (L.map Subtype.val)[(X.q j).val]? = R[(X.q j).val]? at heq
    have h₁ : L[(X.q j).val]? = some (L.get (X.q j)) := List.getElem?_eq_getElem (X.q j).isLt
    have h₂ : R[(X.q j).val]? = some (R.get (q j)) :=
      List.getElem?_eq_getElem (show (X.q j).val < R.length from (q j).isLt)
    rw [List.getElem?_map, h₁, h₂] at heq
    exact Option.some.inj heq
  obtain ⟨P₀, hp₀, hpZ⟩ := lift_offLadderPath hS X.first
  obtain ⟨Q₀, hq₀, hqZ⟩ := lift_offLadderPath hS X.second
  let P' : OffLadderPath S (R.get (q 0)) (R.get (q 2)) := hget 0 ▸ hget 2 ▸ P₀
  let Q' : OffLadderPath S (R.get (q 1)) (R.get (q 3)) := hget 1 ▸ hget 3 ▸ Q₀
  have hp' : P'.walk.support = P₀.walk.support := P₀.support_transport _ _
  have hq' : Q'.walk.support = Q₀.walk.support := Q₀.support_transport _ _
  have hd : Disjoint {x | x ∈ P'.walk.support} {x | x ∈ Q'.walk.support} := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    change x ∈ P'.walk.support at hx
    change x ∈ Q'.walk.support at hx'
    rw [hp', hp₀, List.mem_map] at hx
    rw [hq', hq₀, List.mem_map] at hx'
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, heq⟩ := hx'
    exact Set.disjoint_left.mp X.disjoint ha (Subtype.ext heq ▸ hb)
  let C : AdjacentCrossPaths S hubs (fun j => R.get (q j)) :=
    ⟨P', Q', hd, fun z hz => hpZ z (hp' ▸ hz), fun z hz => hqZ z (hq' ▸ hz)⟩
  have hweak (g : LadderEdge) (j : Fin 4) :
      ¬ (R.get (q j) ∈ segmentVerts S g ∧ R.get (q (j + 2)) ∈ segmentVerts S g) := by
    change ¬ (R.get (q j) ∈ (S.path g).support ∧ R.get (q (j + 2)) ∈ (S.path g).support)
    rw [← hget, ← hget, ← restrictLadder_mem_support S hS, ← restrictLadder_mem_support S hS]
    exact hsep g j
  have hcover (j : Fin 4) : R.get (q j) ∈ segmentVerts S e ∪ segmentVerts S f := by
    have h := hcov j
    rcases h with h | h
    · exact Or.inl (hget j ▸ (restrictLadder_mem_support S hS e _).mp h)
    · exact Or.inr (hget j ▸ (restrictLadder_mem_support S hS f _).mp h)
  have hpI : walkInterior P'.walk = walkInterior P₀.walk := by
    ext x
    change _ ∧ x ≠ R.get (q 0) ∧ x ≠ R.get (q 2) ↔
      _ ∧ x ≠ (L.get (X.q 0)).val ∧ x ≠ (L.get (X.q 2)).val
    rw [hp']
    constructor
    · rintro ⟨h, h₀, h₂⟩
      exact ⟨h, fun he => h₀ (he.trans (hget 0)), fun he => h₂ (he.trans (hget 2))⟩
    · rintro ⟨h, h₀, h₂⟩
      exact ⟨h, fun he => h₀ (he.trans (hget 0).symm), fun he => h₂ (he.trans (hget 2).symm)⟩
  have hqI : walkInterior Q'.walk = walkInterior Q₀.walk := by
    ext x
    change _ ∧ x ≠ R.get (q 1) ∧ x ≠ R.get (q 3) ↔
      _ ∧ x ≠ (L.get (X.q 1)).val ∧ x ≠ (L.get (X.q 3)).val
    rw [hq']
    constructor
    · rintro ⟨h, h₁, h₃⟩
      exact ⟨h, fun he => h₁ (he.trans (hget 1)), fun he => h₃ (he.trans (hget 3))⟩
    · rintro ⟨h, h₁, h₃⟩
      exact ⟨h, fun he => h₁ (he.trans (hget 1).symm), fun he => h₃ (he.trans (hget 3).symm)⟩
  have hregion : (walkInterior C.first.walk ⊆ localExterior S hubs (s, i + 1) ∧
        walkInterior C.second.walk ⊆ localExterior S hubs (s, i + 1)) ∨
      ∃ y ∈ F.boundary S, y ∉ starVertices S (s, i + 1) ∧
        ∃ D : Set V, D ⊆ (S.carrier.verts ∪ range hubs)ᶜ ∧
          (G.induce D).Connected ∧ (∃ x ∈ D, G.Adj y x) ∧
            ∃ z ∈ D, z ∈ C.first.walk.support ∨ z ∈ C.second.walk.support := by
    rcases lifted_patch_path_local_or_escaping (s, i + 1) hS A X.first P₀ hp₀ hP with
      hpL | ⟨y, hy, hyOut, D, hD, hDconn, hyD, z, hz, hzP⟩
    · rcases lifted_patch_path_local_or_escaping (s, i + 1) hS A X.second Q₀ hq₀ hQ with
        hqL | ⟨y, hy, hyOut, D, hD, hDconn, hyD, z, hz, hzQ⟩
      · exact Or.inl ⟨hpI.symm ▸ hpL, hqI.symm ▸ hqL⟩
      · exact Or.inr ⟨y, hy, hyOut, D, hD, hDconn, hyD, z, hz, Or.inr (hq'.symm ▸ hzQ)⟩
    · exact Or.inr ⟨y, hy, hyOut, D, hD, hDconn, hyD, z, hz, Or.inl (hp'.symm ▸ hzP)⟩
  obtain ⟨r, o, hlen₀, h₀, hleft₀⟩ := exists_face_segment_interval S F e heF
  obtain ⟨u, t, hlen₁, h₁, hleft₁⟩ := exists_face_segment_interval S F f hfF
  have finish {g j : LadderEdge} (hg : g.incidentTo (s, i + 1)) (hj : j.incidentTo (s, i + 1))
      (hne : g ≠ j)
      (hcover : ∀ k, R.get (q k) ∈ segmentVerts S g ∪ segmentVerts S j)
      (r u : Bool) (o t : Fin R.length)
      (hfg : DirectedSegment.finish (g, r) = (s, i + 1))
      (hsj : DirectedSegment.start (j, u) = (s, i + 1))
      (h₀ : ∀ k ≤ (directedPath S (g, r)).length,
        R.get (cycleAdvance o k) = (directedPath S (g, r)).getVert k)
      (h₁ : ∀ k ≤ (directedPath S (j, u)).length,
        R.get (cycleAdvance t k) = (directedPath S (j, u)).getVert k)
      (hl : (directedPath S (g, r)).length < R.length)
      (heq : ∀ k, R.get k ∈ segmentVerts S g ↔ cycleOffset o k ≤ (directedPath S (g, r)).length) :
      HasK7Minor G := by
    obtain ⟨σ, he₀, he₁⟩ := exists_arm_permutation s i hg hj hne
    apply hasK7Minor_of_adjacent_cross_intervals M hM hcon s i σ q hq C hweak
      (by simpa only [he₀, he₁] using hcover) r u o t
      (by simpa only [he₀] using hfg) (by simpa only [he₁] using hsj)
      (by rw [he₀]; exact h₀) (by rw [he₁]; exact h₁)
      (by rw [he₀]; exact hl) (by rw [he₀]; exact heq) hregion
  rcases face_intervals_meet_orientation S F hef he hf r u o t h₀ h₁ with h | h
  · exact finish he hf hef hcover r u o t h.1 h.2 h₀ h₁ hlen₀ hleft₀
  · exact finish hf he hef.symm (fun j => (hcover j).elim Or.inr Or.inl)
      u r t o h.1 h.2 h₁ h₀ hlen₁ hleft₁

/-- Every weakly free cross supported in one face patch supplies a
seven-clique minor. -/
theorem hasK7Minor_of_weakly_free_patch_cross [Finite V] (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a)) (hcon : IsKConnected 6 G)
    (hS : S.carrier.verts ⊆ (range hubs)ᶜ) {F : LadderFace}
    (A : FaceAllocation (restrictLadder S hS)) (X : LadderCross (restrictLadder S hS) F)
    (hP : ∀ z ∈ X.first.walk.support, z ∈ A.patchVerts F)
    (hQ : ∀ z ∈ X.second.walk.support, z ∈ A.patchVerts F)
    (hsep₀ : ∀ d, ¬ ((F.boundaryList (restrictLadder S hS)).get (X.q 0) ∈
      segmentVerts (restrictLadder S hS) d ∧ (F.boundaryList (restrictLadder S hS)).get (X.q 2) ∈
      segmentVerts (restrictLadder S hS) d))
    (hsep₁ : ∀ d, ¬ ((F.boundaryList (restrictLadder S hS)).get (X.q 1) ∈
      segmentVerts (restrictLadder S hS) d ∧ (F.boundaryList (restrictLadder S hS)).get (X.q 3) ∈
      segmentVerts (restrictLadder S hS) d)) : HasK7Minor G := by
  classical
  let T := restrictLadder S hS
  let x (j : Fin 4) := (F.boundaryList T).get (X.q j)
  have hsep (d : LadderEdge) (j : Fin 4) :
      ¬ (x j ∈ segmentVerts T d ∧ x (j + 2) ∈ segmentVerts T d) := by
    fin_cases j
    · exact hsep₀ d
    · exact hsep₁ d
    · exact fun h => hsep₀ d ⟨h.2, h.1⟩
    · exact fun h => hsep₁ d ⟨h.2, h.1⟩
  cases F with
  | rim s =>
    by_cases hcover : ∃ j : Fin 104, ∀ k, x k ∈ segmentVerts T (.rim s j) ∪
        segmentVerts T (.rim s (j + 1))
    · obtain ⟨j, hj⟩ := hcover
      have hne : (.rim s j : LadderEdge) ≠ .rim s (j + 1) := fun h =>
        LadderEdge.ends_ne (.rim s j) (congrArg LadderEdge.start h)
      exact hasK7Minor_of_adjacent_patch_cross M hM hcon hS A X hP hQ hsep s j hne
        (Or.inr rfl) (Or.inl rfl) rfl rfl hj
    · exact hasK7Minor_of_free_rim_cross_off_hubs M s hS rfl X.q X.order X.first X.second X.disjoint
        (fun e j _ => hsep (.rim s e) j) (fun e h => hcover ⟨e, h⟩)
  | cell c =>
    by_cases hcover : ∃ j : Fin 4, ∀ k, x k ∈ segmentVerts T (cellStep c j).1 ∪
        segmentVerts T (cellStep c (j + 1)).1
    · obtain ⟨j, hj⟩ := hcover
      have hne : (cellStep c j).1 ≠ (cellStep c (j + 1)).1 := by
        intro h
        have heq := congrArg Fin.val (cellStep_edge_injective c h)
        simp only [Fin.val_add, Fin.val_one] at heq
        have := j.isLt
        omega
      have huses (k : Fin 4) : (LadderFace.cell c).uses (cellStep c k).1 := by
        fin_cases k
        · rfl
        · exact Or.inr rfl
        · rfl
        · exact Or.inl rfl
      obtain ⟨v, he, hf⟩ := cell_adjacent_incident c j
      have hv : (v.1, v.2 - 1 + 1) = v := by rw [sub_add_cancel]
      exact hasK7Minor_of_adjacent_patch_cross M hM hcon hS A X hP hQ hsep v.1 (v.2 - 1)
        hne (hv.symm ▸ he) (hv.symm ▸ hf) (huses j) (huses (j + 1)) hj
    · exact hasK7Minor_of_free_cell_cross_off_hubs M c hS rfl X.q X.order X.first X.second X.disjoint
        (fun e j _ => hsep (cellStep c e).1 j) (fun e h => hcover ⟨e, h⟩)

end Paper2.ExtNT2016
