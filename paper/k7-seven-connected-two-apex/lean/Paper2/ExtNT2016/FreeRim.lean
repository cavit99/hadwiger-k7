module

public import Paper2.ExtNT2016.RimCoordinates
public import Paper2.ExtNT2016.RimRotation
public import Paper2.ExtNT2016.RimCrossLift
public import Paper2.ExtNT2016.FreeCell
public import Paper2.ExtNT2016.JumpLift
import Paper2.ExtNT2016.ChordTwist

/-! A free cross on either subdivided rim yields the required minor. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

private def reverseOffLadder {u v : V} (P : OffLadderPath S u v) : OffLadderPath S v u where
  walk := P.walk.reverse
  isPath := P.walk.isPath_reverse_iff.mpr P.isPath
  start_mem := P.end_mem
  end_mem := P.start_mem
  nontrivial := fun h => P.nontrivial (Walk.nil_reverse.mp h)
  internal_off := fun x hx hv hu => P.internal_off x
    (List.mem_reverse.mp (P.walk.support_reverse ▸ hx)) hu hv
  chord_if_short := fun h hc => P.chord_if_short (P.walk.length_reverse ▸ h) hc.symm

private theorem reverse_mem {u v x : V} (P : OffLadderPath S u v) :
    x ∈ (reverseOffLadder P).walk.support ↔ x ∈ P.walk.support := by
  change x ∈ P.walk.reverse.support ↔ _
  rw [Walk.support_reverse, List.mem_reverse]

private structure RimPaths (S : LadderSubdivision G) (hubs : Fin 2 ↪ V) (x : Fin 4 → V) where
  first : OffLadderPath S (x 0) (x 2)
  second : OffLadderPath S (x 1) (x 3)
  disjoint : Disjoint {v | v ∈ first.walk.support} {v | v ∈ second.walk.support}
  first_off : ∀ v ∈ first.walk.support, v ∉ range hubs
  second_off : ∀ v ∈ second.walk.support, v ∉ range hubs

private theorem rotatePaths {x : Fin 4 → V} (R : RimPaths S hubs x) (k : Fin 4) :
    Nonempty (RimPaths S hubs (fun j => x (j + k))) := by
  have hP : {v | v ∈ (reverseOffLadder R.first).walk.support} =
      {v | v ∈ R.first.walk.support} := Set.ext (fun _ => reverse_mem R.first)
  have hQ : {v | v ∈ (reverseOffLadder R.second).walk.support} =
      {v | v ∈ R.second.walk.support} := Set.ext (fun _ => reverse_mem R.second)
  have hPZ : ∀ v ∈ (reverseOffLadder R.first).walk.support, v ∉ range hubs :=
    fun v hv => R.first_off v ((reverse_mem R.first).mp hv)
  have hQZ : ∀ v ∈ (reverseOffLadder R.second).walk.support, v ∉ range hubs :=
    fun v hv => R.second_off v ((reverse_mem R.second).mp hv)
  fin_cases k
  · exact ⟨⟨R.first, R.second, R.disjoint, R.first_off, R.second_off⟩⟩
  · exact ⟨⟨R.second, reverseOffLadder R.first, hP.symm ▸ R.disjoint.symm, R.second_off, hPZ⟩⟩
  · exact ⟨⟨reverseOffLadder R.first, reverseOffLadder R.second,
      hP.symm ▸ hQ.symm ▸ R.disjoint, hPZ, hQZ⟩⟩
  · exact ⟨⟨reverseOffLadder R.second, R.first, hQ.symm ▸ R.disjoint.symm, hQZ, R.first_off⟩⟩

/-- A free rim cross whose paths avoid the hubs gives a seven-clique
minor after at most one prior vane omission. -/
theorem RetainedVanes.hasK7Minor_of_free_boundary_rim_cross {kept : Set (Fin 52)}
    (B : RetainedVanes S hubs kept) (hkept : keptᶜ.ncard ≤ 1)
    (s : Fin 2) (q : Fin 4 → Fin ((LadderFace.rim s).boundaryList S).length) (hq : StrictMono q)
    (P : OffLadderPath S (((LadderFace.rim s).boundaryList S).get (q 0))
      (((LadderFace.rim s).boundaryList S).get (q 2)))
    (Q : OffLadderPath S (((LadderFace.rim s).boundaryList S).get (q 1))
      (((LadderFace.rim s).boundaryList S).get (q 3)))
    (hP : ∀ v ∈ P.walk.support, v ∉ range hubs) (hQ : ∀ v ∈ Q.walk.support, v ∉ range hubs)
    (hd : Disjoint {v | v ∈ P.walk.support} {v | v ∈ Q.walk.support})
    (hsep : ∀ (e : Fin 104) (i : Fin 4), i.val < 2 →
      ¬ (((LadderFace.rim s).boundaryList S).get (q i) ∈ (S.path (.rim s e)).support ∧
        ((LadderFace.rim s).boundaryList S).get (q (i + 2)) ∈ (S.path (.rim s e)).support))
    (hfree : ∀ e : Fin 104, ¬ ∀ i,
      ((LadderFace.rim s).boundaryList S).get (q i) ∈ (S.path (.rim s e)).support ∨
      ((LadderFace.rim s).boundaryList S).get (q i) ∈ (S.path (.rim s (e + 1))).support) :
    HasK7Minor G := by
  classical
  let x (i : Fin 4) := ((LadderFace.rim s).boundaryList S).get (q i)
  choose p hpi hpv using fun i => RimPosition.exists_position (q i)
  have hord {i j : Fin 4} (h : i < j) := RimPosition.order
    (show (p i).index < (p j).index by rw [hpi, hpi]; exact hq h)
  have hmon : Monotone fun i => (p i).step := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hj
    · exact le_rfl
    · exact (hord hj).elim (fun h => h.le) (fun h => h.1.le)
  obtain ⟨k, a, ham, haf, hal, hra⟩ := exists_large_rim_gap (fun i => (p i).step) hmon
  let rp (i : Fin 4) := p (i + k)
  let step (i : Fin 4) := ((rp i).step - evenColumn a).val
  let pos (i : Fin 4) := (rp i).offset
  have hstep (i : Fin 4) : step i + 1 < 104 := by
    have hi : step i ≤ step 3 := ham (show i ≤ (3 : Fin 4) from Fin.le_last i)
    change step 3 ≤ 102 at hal
    omega
  have hcol (i : Fin 4) : evenColumn a + (⟨step i, by have := hstep i; omega⟩ : Fin 104) =
      (rp i).step := by
    change evenColumn a + ((rp i).step - evenColumn a) = (rp i).step
    rw [add_comm, sub_add_cancel]
  have hpos {i j : Fin 4} (hij : i < j) (he : step i = step j) : pos i < pos j := by
    have hm' := hord (hra hij he)
    have hEq : (rp i).step = (rp j).step :=
      (hcol i).symm.trans ((congrArg (evenColumn a + ·) (Fin.ext he)).trans (hcol j))
    exact (hm'.resolve_left (fun h => h.ne hEq)).2
  have hclosed (e : ℕ) (he : e < 104) (i : Fin 4) (hi : RimFootOn step pos e i) :
      x (i + k) ∈ (S.path (.rim s (evenColumn a + ⟨e, he⟩))).support := by
    change ((LadderFace.rim s).boundaryList S).get (q (i + k)) ∈ _
    rw [← hpv]
    apply (RimPosition.on_segment (rp i) _).mpr
    rcases hi with hi | ⟨hi, hz⟩
    · exact Or.inl ((hcol i).symm.trans (congrArg (evenColumn a + ·) (Fin.ext hi)))
    · refine Or.inr ⟨(hcol i).symm.trans ?_, hz⟩
      rw [add_assoc]
      congr 1
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one]
      change step i = (e + 1) % 104
      have hlt : e + 1 < 104 := by have := hstep i; omega
      rw [Nat.mod_eq_of_lt hlt]
      exact hi
  have hsep' (e : Fin 104) (i : Fin 4) :
      ¬ (x i ∈ (S.path (.rim s e)).support ∧ x (i + 2) ∈ (S.path (.rim s e)).support) := by
    by_cases hi : i.val < 2
    · exact hsep e i hi
    · have hi' : (i + 2).val < 2 := by
        rw [Fin.val_add]
        change (i.val + 2) % 4 < 2
        have := i.isLt
        omega
      have he : i + 2 + 2 = i := by rw [add_assoc, show (2 : Fin 4) + 2 = 0 from rfl, add_zero]
      intro H
      exact hsep e (i + 2) hi' ⟨H.2, he.symm ▸ H.1⟩
  obtain ⟨c, hc, hc'⟩ := exists_ordered_rim_assignment step pos ham
    (fun _ _ hij he => lt_of_le_of_lt (Nat.zero_le _) (hpos hij he)) (by
      intro i e _ H
      have he : e < 104 := by rcases H.1 with h | ⟨h, _⟩ <;> have := hstep i <;> omega
      apply hsep' (evenColumn a + ⟨e, he⟩) (i + k)
      refine ⟨hclosed e he i H.1, ?_⟩
      have href : i + k + 2 = i + 2 + k := by abel
      rw [href]
      exact hclosed e he (i + 2) H.2) (by
      intro e H
      have he : e < 104 := by
        rcases H 0 with (h | ⟨h, _⟩) | (h | ⟨h, _⟩) <;> have := hstep 0 <;> omega
      apply hfree (evenColumn a + ⟨e, he⟩)
      intro j
      let i := j - k
      have hi : i + k = j := sub_add_cancel _ _
      obtain h | h := H i
      · exact Or.inl (hi ▸ hclosed e he i h)
      · have he' : e + 1 < 104 := by
          rcases h with h | ⟨h, _⟩ <;> have := hstep i <;> omega
        have heq : (evenColumn a + (⟨e, he⟩ : Fin 104)) + 1 = evenColumn a + ⟨e+1, he'⟩ := by
          rw [add_assoc]
          congr 1
          exact Fin.ext (by rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt he'])
        rw [heq]
        exact Or.inr (hi ▸ hclosed (e+1) he' i h))
  obtain ⟨R⟩ := rotatePaths (⟨P, Q, hd, hP, hQ⟩ : RimPaths S hubs x) k
  let D (t : Fin 2) : OffLadderPath S (x (rimPathStart t + k)) (x (rimPathStart t + 2 + k)) := by
    refine Fin.cases (motive := fun t => OffLadderPath S (x (rimPathStart t + k))
      (x (rimPathStart t + 2 + k))) R.first ?_ t
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact R.second
  have hDZ (t : Fin 2) (v : V) (hv : v ∈ (D t).walk.support) : v ∉ range hubs := by
    fin_cases t
    · exact R.first_off v hv
    · exact R.second_off v hv
  have hc₀ : 23 ≤ c 0 := by
    change 23 ≤ step 0 at haf
    rcases hc' 0 with he | ⟨he, _⟩
    · exact he.symm ▸ haf
    · rw [he]
      omega
  have hfeet (i : Fin 4) :
      (S.path (.rim s (evenColumn a + ⟨step i, by have := hstep i; omega⟩))).getVert (pos i) =
        x (i + k) := by
    rw [hcol i]
    exact hpv (i + k)
  have hOut (t : Fin 2) : walkInterior (D t).walk ⊆ (S.carrier.verts ∪ range hubs)ᶜ := by
    rintro v ⟨hv, hu, hw⟩ H
    exact H.elim ((D t).internal_off v hv hu hw) (hDZ t v hv)
  exact B.hasK7Minor_of_ordered_rim_paths_with_reservations hkept s a step pos c hstep hc hc₀ hc'
    (fun _ _ hij he => hpos hij he)
    (fun i => (hcol i).symm ▸ (rp i).isLt) hfeet
    (fun t => (D t).walk) (fun t => (D t).isPath) (fun t => (D t).nontrivial) hOut R.disjoint

/-- A free rim cross whose paths avoid the hubs gives a seven-clique
minor in a feasible mould. -/
theorem hasK7Minor_of_free_boundary_rim_cross (M : FeasibleMould S hubs) (_hn : ¬ United M)
    (s : Fin 2) (q : Fin 4 → Fin ((LadderFace.rim s).boundaryList S).length) (hq : StrictMono q)
    (P : OffLadderPath S (((LadderFace.rim s).boundaryList S).get (q 0))
      (((LadderFace.rim s).boundaryList S).get (q 2)))
    (Q : OffLadderPath S (((LadderFace.rim s).boundaryList S).get (q 1))
      (((LadderFace.rim s).boundaryList S).get (q 3)))
    (hP : ∀ v ∈ P.walk.support, v ∉ range hubs) (hQ : ∀ v ∈ Q.walk.support, v ∉ range hubs)
    (hd : Disjoint {v | v ∈ P.walk.support} {v | v ∈ Q.walk.support})
    (hsep : ∀ (e : Fin 104) (i : Fin 4), i.val < 2 →
      ¬ (((LadderFace.rim s).boundaryList S).get (q i) ∈ (S.path (.rim s e)).support ∧
        ((LadderFace.rim s).boundaryList S).get (q (i + 2)) ∈ (S.path (.rim s e)).support))
    (hfree : ∀ e : Fin 104, ¬ ∀ i,
      ((LadderFace.rim s).boundaryList S).get (q i) ∈ (S.path (.rim s e)).support ∨
      ((LadderFace.rim s).boundaryList S).get (q i) ∈ (S.path (.rim s (e + 1))).support) :
    HasK7Minor G := by
  classical
  let B (i : (univ : Set (Fin 52))) : VaneBag M i.val := Classical.choice (exists_vaneBag M i.val)
  exact (RetainedVanes.ofCast M B).hasK7Minor_of_free_boundary_rim_cross
    (by simp) s q hq P Q hP hQ hd hsep hfree

/-- A free cross in a rim of the hub-deleted graph yields a seven-clique
minor of the original graph. -/
theorem hasK7Minor_of_free_rim_cross_off_hubs (M : FeasibleMould S hubs) (s : Fin 2)
    (h : S.carrier.verts ⊆ (range hubs)ᶜ) {T : LadderSubdivision (delete G (range hubs))}
    (hT : T = restrictLadder S h)
    (q : Fin 4 → Fin ((LadderFace.rim s).boundaryList T).length) (hq : StrictMono q)
    (P : OffLadderPath T (((LadderFace.rim s).boundaryList T).get (q 0))
      (((LadderFace.rim s).boundaryList T).get (q 2)))
    (Q : OffLadderPath T (((LadderFace.rim s).boundaryList T).get (q 1))
      (((LadderFace.rim s).boundaryList T).get (q 3)))
    (hd : Disjoint {v | v ∈ P.walk.support} {v | v ∈ Q.walk.support})
    (hsep : ∀ (e : Fin 104) (i : Fin 4), i.val < 2 →
      ¬ (((LadderFace.rim s).boundaryList T).get (q i) ∈ (T.path (.rim s e)).support ∧
        ((LadderFace.rim s).boundaryList T).get (q (i + 2)) ∈ (T.path (.rim s e)).support))
    (hfree : ∀ e : Fin 104, ¬ ∀ i,
      ((LadderFace.rim s).boundaryList T).get (q i) ∈ (T.path (.rim s e)).support ∨
      ((LadderFace.rim s).boundaryList T).get (q i) ∈ (T.path (.rim s (e + 1))).support) :
    HasK7Minor G := by
  classical
  by_cases hUnited : United M
  · exact hasK7Minor_of_united M hUnited
  subst T
  let L := (LadderFace.rim s).boundaryList (restrictLadder S h)
  let R := (LadderFace.rim s).boundaryList S
  have hmap : L.map Subtype.val = R := restrictLadder_boundaryList S h _
  have hlen : L.length = R.length := by simpa only [List.length_map] using congrArg List.length hmap
  let r (j : Fin 4) : Fin R.length := Fin.cast hlen (q j)
  have hr : StrictMono r := fun _ _ h => hq h
  have hget (j : Fin 4) : (L.get (q j)).val = R.get (r j) := by
    have he := congrArg (fun l : List V => l[(q j).val]?) hmap
    change (L.map Subtype.val)[(q j).val]? = R[(q j).val]? at he
    have h₁ : L[(q j).val]? = some (L.get (q j)) := List.getElem?_eq_getElem (q j).isLt
    have h₂ : R[(q j).val]? = some (R.get (r j)) :=
      List.getElem?_eq_getElem (show (q j).val < R.length from (r j).isLt)
    rw [List.getElem?_map, h₁, h₂] at he
    exact Option.some.inj he
  obtain ⟨P₀, hp, hpZ⟩ := lift_offLadderPath h P
  obtain ⟨Q₀, hq', hqZ⟩ := lift_offLadderPath h Q
  let P' : OffLadderPath S (R.get (r 0)) (R.get (r 2)) := hget 0 ▸ hget 2 ▸ P₀
  let Q' : OffLadderPath S (R.get (r 1)) (R.get (r 3)) := hget 1 ▸ hget 3 ▸ Q₀
  have hP' : P'.walk.support = P₀.walk.support := P₀.support_transport _ _
  have hQ' : Q'.walk.support = Q₀.walk.support := Q₀.support_transport _ _
  apply hasK7Minor_of_free_boundary_rim_cross M hUnited s r hr P' Q'
  · simpa only [hP'] using hpZ
  · simpa only [hQ'] using hqZ
  · apply Set.disjoint_left.mpr
    intro x hxp hxq
    change x ∈ P'.walk.support at hxp
    change x ∈ Q'.walk.support at hxq
    rw [hP', hp, List.mem_map] at hxp
    rw [hQ', hq', List.mem_map] at hxq
    obtain ⟨a, ha, rfl⟩ := hxp
    obtain ⟨b, hb, hab⟩ := hxq
    exact Set.disjoint_left.mp hd ha (Subtype.ext hab ▸ hb)
  · intro e i hi
    rw [← hget, ← hget, ← restrictLadder_mem_support S h, ← restrictLadder_mem_support S h]
    exact hsep e i hi
  · intro e he
    apply hfree e
    intro i
    specialize he i
    rw [← hget, ← restrictLadder_mem_support S h, ← restrictLadder_mem_support S h] at he
    exact he

end Paper2.ExtNT2016
