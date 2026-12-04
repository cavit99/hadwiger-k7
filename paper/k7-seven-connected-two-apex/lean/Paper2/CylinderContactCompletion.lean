module

public import Paper2.CylinderContactMarks
public import Paper2.CylinderMarkedGrid
public import Paper2.HandoffStationary

/-! Complete the three-apex case in the marked ring grid. -/

@[expose] public section

namespace Paper2.CylinderContact

open SimpleGraph Set
open CylinderRotation

variable {V : Type} {G : SimpleGraph V} {n t : ℕ}

theorem lift_connected {W : Type} {H : SimpleGraph W} (M : MinorModel H G)
    (X : Set W) (hx : (H.induce X).Connected) : (G.induce (M.liftSet X)).Connected := by
  let one : MinorModel (clique 1) H := {
    bag := fun _ => X
    connected := fun _ => hx
    disjoint := fun i j h => (h ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim
    contact := fun i j h => (h.ne ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim }
  exact (one.comp M).connected 0

theorem lift_disjoint {W : Type} {H : SimpleGraph W} (M : MinorModel H G)
    {X Y : Set W} (h : Disjoint X Y) : Disjoint (M.liftSet X) (M.liftSet Y) := by
  rw [Set.disjoint_left]
  rintro x ⟨i, hi, hx⟩ ⟨j, hj, hy⟩
  by_cases he : i = j
  · exact Set.disjoint_left.mp h hi (he.symm ▸ hj)
  · exact Set.disjoint_left.mp (M.disjoint he) hx hy

private def attach_bags {W : Type} {H : SimpleGraph W} (M : MinorModel (clique 4) H)
    (E : Fin 4 → Set W) (hconn : ∀ i, (H.induce (E i)).Connected)
    (hattach : ∀ i, ∃ u ∈ M.bag i, ∃ v ∈ E i, H.Adj u v)
    (hcross : ∀ i j, Disjoint (M.bag i) (E j)) (hext : Pairwise fun i j => Disjoint (E i) (E j)) :
    MinorModel (clique 4) H where
  bag i := M.bag i ∪ E i
  connected i := by
    obtain ⟨u, hu, v, hv, he⟩ := hattach i
    exact H.connected_induce_union (M.connected i).preconnected (hconn i).preconnected hu hv he
  disjoint := by
    intro i j h
    rw [Set.disjoint_left]
    rintro x (hi | hi) (hj | hj)
    · exact Set.disjoint_left.mp (M.disjoint h) hi hj
    · exact Set.disjoint_left.mp (hcross i j) hi hj
    · exact Set.disjoint_left.mp (hcross j i) hj hi
    · exact Set.disjoint_left.mp (hext h) hi hj
  contact := by
    intro i j h
    obtain ⟨x, hx, y, hy, he⟩ := M.contact h
    exact ⟨x, Or.inl hx, y, Or.inl hy, he⟩

def ringVertices (i : Fin n) : Set (CylinderCoordinate n t) := {x | (ofLex x).1 = i}

theorem ringVertices_connected (ht : 3 ≤ t) (i : Fin n) :
    ((ringGrid n t).induce (ringVertices (t := t) i)).Connected := by
  let r (j : Fin t) : ringVertices (t := t) i := ⟨cell i j, rfl⟩
  let H := (ringGrid n t).induce (ringVertices (t := t) i)
  have hr (j : Fin t) : H.Adj (r j) (r (nextRail j)) :=
    Or.inl ⟨rfl, nextRail_adj (by omega)⟩
  have hiter (k : ℕ) : H.Reachable (r (firstRail ht)) (r ((nextRail^[k]) (firstRail ht))) := by
    induction k with
    | zero => exact Reachable.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hr _).reachable
  refine (connected_iff_exists_forall_reachable (G := H)).mpr ⟨r (firstRail ht), ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨k, -, he⟩ := visits_each_rail (firstRail ht) (ofLex x).2
  have e : r (ofLex x).2 = ⟨x, hx⟩ :=
    Subtype.ext (ofLex.injective (Prod.ext hx.symm rfl))
  rw [← e, ← he]
  exact hiter k

theorem hop {a b : Fin n} (h : a.val + 1 = b.val) (r : Fin t) :
    (ringGrid n t).Adj (cell a r) (cell b r) := Or.inr ⟨rfl, Or.inl h⟩

/-- The four moving bags of the cylinder handoff each visit three
prescribed contacts, with two nominated vertices at each end. -/
theorem four_marked_handoff (ht : 3 ≤ t) (hlen : 8 + 14 * (2 * (t - 1)) ≤ n)
    (M : MinorModel (ringGrid n t) G) (apex : Fin 3 → V)
    (sees : ∀ (i : Fin n) (j : Fin 3), ∃ k, ∃ x ∈ M.bag (cell i k), G.Adj (apex j) x) :
    let d := 2 * (t - 1)
    let a : Fin n := ⟨3, by omega⟩
    let b : Fin n := ⟨7 + 14 * d, by dsimp [d]; omega⟩
    ∃ C : MinorModel (clique 4) (ringGrid n t),
      (∀ i, C.bag i ⊆ {x | a.val ≤ (ofLex x).1.val ∧ (ofLex x).1.val ≤ b.val}) ∧
      (∀ (j : Fin 3) (i : Fin 4), ∃ x ∈ (C.comp M).bag i, G.Adj (apex j) x) ∧
      cell a (firstRail ht) ∈ C.bag 0 ∧ cell a (nextRail (firstRail ht)) ∈ C.bag 1 ∧
      cell b (firstRail ht) ∈ C.bag 2 ∧ cell b (nextRail (firstRail ht)) ∈ C.bag 3 := by
  classical
  let d := 2 * (t - 1)
  let left (i : Fin 8) : Fin n := ⟨3 + d * i.val, by
    have h := Nat.mul_le_mul_left d (show i.val ≤ 7 by have := i.isLt; omega)
    have hn : 8 + 14 * d ≤ n := hlen
    omega⟩
  let right (i : Fin 8) : Fin n := ⟨7 + 7 * d + d * i.val, by
    have h := Nat.mul_le_mul_left d (show i.val ≤ 7 by have := i.isLt; omega)
    have hn : 8 + 14 * d ≤ n := hlen
    omega⟩
  let gate : Fin n := ⟨4 + 7 * d, by have hn : 8 + 14 * d ≤ n := hlen; omega⟩
  have gateEnd : gate.val + 2 < n := by
    change 4 + 7 * d + 2 < n
    have hn : 8 + 14 * d ≤ n := hlen
    omega
  have leftSpace (i : Fin 7) : (left i.castSucc).val + d ≤ (left i.succ).val := by
    change 3 + d * i.val + d ≤ 3 + d * (i.val + 1)
    rw [Nat.mul_succ]
    omega
  have rightSpace (i : Fin 7) : (right i.castSucc).val + d ≤ (right i.succ).val := by
    change 7 + 7 * d + d * i.val + d ≤ 7 + 7 * d + d * (i.val + 1)
    rw [Nat.mul_succ]
    omega
  obtain ⟨P, pMarks⟩ := marked_routes ht M apex sees left leftSpace
  obtain ⟨Q, qMarks⟩ := marked_routes ht M apex sees right rightSpace
  obtain ⟨K, inGate, k₀, k₁, k₂, k₃⟩ := localized_handoff ht gate gateEnd
  let T (i : Fin 4) : Set (CylinderCoordinate n t) :=
    if i.val = 0 then walkVertices P.first else if i.val = 1 then walkVertices P.second
    else if i.val = 2 then walkVertices Q.first else walkVertices Q.second
  have tConn (i : Fin 4) : ((ringGrid n t).induce (T i)).Connected := by
    fin_cases i
    · exact P.first.connected_induce_support
    · exact P.second.connected_induce_support
    · exact Q.first.connected_induce_support
    · exact Q.second.connected_induce_support
  have leftEnd : (left (Fin.last 7)).val + 1 = gate.val := by
    change 3 + d * 7 + 1 = 4 + 7 * d
    rw [Nat.mul_comm d 7]
    omega
  have rightStart : gate.val + 2 + 1 = (right 0).val := by
    change 4 + 7 * d + 2 + 1 = 7 + 7 * d + d * 0
    omega
  have tAttach (i : Fin 4) : ∃ u ∈ K.bag i, ∃ v ∈ T i, (ringGrid n t).Adj u v := by
    fin_cases i
    · exact ⟨_, k₀, _, P.first.end_mem_support, (hop leftEnd _).symm⟩
    · exact ⟨_, k₁, _, P.second.end_mem_support, (hop leftEnd _).symm⟩
    · exact ⟨_, k₂, _, Q.first.start_mem_support, hop rightStart _⟩
    · exact ⟨_, k₃, _, Q.second.start_mem_support, hop rightStart _⟩
  have tCross (i j : Fin 4) : Disjoint (K.bag i) (T j) := by
    rw [Set.disjoint_left]
    intro x hx hy
    have hIn : gate.val ≤ (ofLex x).1.val ∧ (ofLex x).1.val ≤ gate.val + 2 := inGate i hx
    fin_cases j
    · have h := (P.inside (Or.inl hy)).2
      omega
    · have h := (P.inside (Or.inr hy)).2
      omega
    · have h := (Q.inside (Or.inl hy)).1
      omega
    · have h := (Q.inside (Or.inr hy)).1
      omega
  have extOpp : Disjoint (walkVertices P.first ∪ walkVertices P.second)
      (walkVertices Q.first ∪ walkVertices Q.second) := by
    rw [Set.disjoint_left]
    intro x hx hy
    have h := (P.inside hx).2
    have hh := (Q.inside hy).1
    omega
  have extDisj : Pairwise fun i j => Disjoint (T i) (T j) := by
    intro i j hne
    have forward : ∀ i j : Fin 4, i < j → Disjoint (T i) (T j) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> norm_num at h
      · exact P.disjoint
      · exact extOpp.mono Set.subset_union_left Set.subset_union_left
      · exact extOpp.mono Set.subset_union_left Set.subset_union_right
      · exact extOpp.mono Set.subset_union_right Set.subset_union_left
      · exact extOpp.mono Set.subset_union_right Set.subset_union_right
      · exact Q.disjoint
    exact (lt_or_gt_of_ne hne).elim (forward i j) (fun h => (forward j i h).symm)
  let K' := attach_bags K T tConn tAttach tCross extDisj
  let C := K'.comp M
  have hMot (a : Fin 3) (i : Fin 4) : ∃ x ∈ C.bag i, G.Adj (apex a) x := by
    fin_cases i
    · obtain ⟨j, x, hx, hxa, hc⟩ := pMarks a 0
      rw [ite_eq_left (rfl : (0 : Fin 2) = 0)] at hc
      exact ⟨x, ⟨_, Or.inr hc, hx⟩, hxa⟩
    · obtain ⟨j, x, hx, hxa, hc⟩ := pMarks a 1
      rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] at hc
      exact ⟨x, ⟨_, Or.inr hc, hx⟩, hxa⟩
    · obtain ⟨j, x, hx, hxa, hc⟩ := qMarks a 0
      rw [ite_eq_left (rfl : (0 : Fin 2) = 0)] at hc
      exact ⟨x, ⟨_, Or.inr hc, hx⟩, hxa⟩
    · obtain ⟨j, x, hx, hxa, hc⟩ := qMarks a 1
      rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] at hc
      exact ⟨x, ⟨_, Or.inr hc, hx⟩, hxa⟩
  have rightEnd : right (Fin.last 7) = ⟨7 + 14 * d, by have hn : 8 + 14 * d ≤ n := hlen; omega⟩ :=
    Fin.ext (by change 7 + 7 * d + d * 7 = 7 + 14 * d; rw [Nat.mul_comm d 7]; omega)
  refine ⟨K', ?_, hMot, Or.inr P.first.start_mem_support, Or.inr P.second.start_mem_support,
    Or.inr (rightEnd ▸ Q.first.end_mem_support), Or.inr (rightEnd ▸ Q.second.end_mem_support)⟩
  intro i x hx
  rcases hx with hx | hx
  · have hin := inGate i hx
    change 4 + 7 * d ≤ (ofLex x).1.val ∧ (ofLex x).1.val ≤ 4 + 7 * d + 2 at hin
    change 3 ≤ (ofLex x).1.val ∧ (ofLex x).1.val ≤ 7 + 14 * d
    omega
  · have leftScope (hx : x ∈ walkVertices P.first ∪ walkVertices P.second) :
        3 ≤ (ofLex x).1.val ∧ (ofLex x).1.val ≤ 7 + 14 * d := by
      have hin := P.inside hx
      change 3 + d * 0 ≤ (ofLex x).1.val ∧ (ofLex x).1.val ≤ 3 + d * 7 at hin
      rw [Nat.mul_comm d 7] at hin
      omega
    have rightScope (hx : x ∈ walkVertices Q.first ∪ walkVertices Q.second) :
        3 ≤ (ofLex x).1.val ∧ (ofLex x).1.val ≤ 7 + 14 * d := by
      have hin := Q.inside hx
      change 7 + 7 * d + d * 0 ≤ (ofLex x).1.val ∧ (ofLex x).1.val ≤ 7 + 7 * d + d * 7 at hin
      rw [Nat.mul_comm d 7] at hin
      omega
    fin_cases i
    · exact leftScope (Or.inl hx)
    · exact leftScope (Or.inr hx)
    · exact rightScope (Or.inl hx)
    · exact rightScope (Or.inr hx)

/-- The cylinder handoff, twelve marked visits and three completion
rings together give a seven-clique minor. -/
theorem hasK7Minor_of_marks (ht : 3 ≤ t) (hlen : 8 + 14 * (2 * (t - 1)) ≤ n)
    (M : MinorModel (ringGrid n t) G) (apex : Fin 3 ↪ V)
    (avoids : ∀ i, Disjoint (M.bag i) (range apex))
    (sees : ∀ (i : Fin n) (j : Fin 3), ∃ k, ∃ x ∈ M.bag (cell i k), G.Adj (apex j) x) :
    HasK7Minor G := by
  classical
  obtain ⟨K', hInside, hMot, -, -, -, -⟩ := four_marked_handoff ht hlen M apex sees
  let C := K'.comp M
  let pair : StationaryPair 3 ≃ Fin 3 := Fintype.equivOfCardEq (by decide)
  let reserve (p : StationaryPair 3) : Fin n := ⟨(pair p).val, by have := (pair p).isLt; omega⟩
  let support (p : StationaryPair 3) := M.liftSet (ringVertices (t := t) (reserve p))
  have resAvoid (p : StationaryPair 3) (i : Fin 4) :
      Disjoint (ringVertices (t := t) (reserve p)) (K'.bag i) := by
    rw [Set.disjoint_left]
    intro x hx hy
    have hx' : (ofLex x).1.val < 3 := by
      have e : (ofLex x).1 = reserve p := hx
      rw [e]
      exact (pair p).isLt
    exact (Nat.not_le_of_lt hx') (hInside i hy).1
  have resSees (p : StationaryPair 3) (j : Fin 3) : ∃ x ∈ support p, G.Adj (apex j) x := by
    obtain ⟨k, x, hx, hadj⟩ := sees (reserve p) j
    exact ⟨x, ⟨cell (reserve p) k, rfl, hx⟩, hadj⟩
  let F : StationaryCompletion G 3 C := {
    root := apex
    support := support
    connected := fun p => lift_connected M _ (ringVertices_connected ht (reserve p))
    disjoint := by
      intro p q he
      apply lift_disjoint M
      rw [Set.disjoint_left]
      intro x hx hy
      have hv : reserve p = reserve q := hx.symm.trans hy
      exact he (pair.injective (Fin.ext (congrArg (fun (i : Fin n) => i.val) hv)))
    avoids_roots := by
      rintro p i ⟨j, -, hj⟩
      exact Set.disjoint_left.mp (avoids j) hj ⟨i, rfl⟩
    avoids_core := fun p i => lift_disjoint M (resAvoid p i)
    root_avoids_core := by
      rintro i j ⟨k, -, hk⟩
      exact Set.disjoint_left.mp (avoids k) hk ⟨i, rfl⟩
    left_contact := fun p => resSees p p.val.1
    right_contact := fun p => resSees p p.val.2
    sees_core := hMot }
  exact ⟨F.model⟩

end Paper2.CylinderContact

namespace Paper2.CylindricalPortion

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S : Set V} {m t : ℕ}

/-- Three common stationary contacts force a seven-clique minor. All
contact vertices come from actual layers of the amalgamated portion. -/
theorem hasK7Minor_of_three_contacts [Finite V] (P : CylindricalPortion G S m t)
    (hsize : cylinderBlockCount t ≤ m) (hs : 3 ≤ S.ncard)
    (cover : ∀ i, (⋃ j, (P.cycle i).bag j) = univ)
    (contacts : ∀ i v, v ∈ S → ∃ x ∈ (P.layer i).verts, G.Adj x v) : HasK7Minor G := by
  classical
  let := Fintype.ofFinite S
  let e : Fin (S.ncard) ≃ S := (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard S)).symm
  let apex : Fin 3 ↪ V := ⟨fun i => (e (Fin.castLE hs i)).val, fun _ _ he =>
    Fin.castLE_injective hs (e.injective (Subtype.ext he))⟩
  let d := 2 * (t - 1)
  let r := 7 + 14 * d
  have hscale : 56 * t + 15 ≤ cylinderBlockCount t := by
    unfold cylinderBlockCount
    simp only [pow_succ, pow_zero, one_mul, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    omega
  have hr : 2 * r + 1 ≤ m := by dsimp [r, d]; omega
  obtain ⟨M, hM, hsees⟩ := P.grouped_has_marked_grid hr cover contacts
  exact CylinderContact.hasK7Minor_of_marks P.circumference (by dsimp [r, d]; omega) M apex
    (fun i => (hM i).mono_right (by rintro _ ⟨j, rfl⟩; exact (e (Fin.castLE hs j)).property))
    (fun i j => by
      obtain ⟨k, x, hx, h⟩ := hsees i (apex j) (e (Fin.castLE hs j)).property
      exact ⟨k, x, hx, h.symm⟩)

/-- The drawn-cylinder theorem is reduced to its exactly-two contact
case. The cases with zero, one, or three or more common contacts
are closed from the actual homogenised portion. -/
theorem reduce_drawn_cylinder_to_two [Finite V] (P : CylindricalPortion G S m t)
    (ext : BoundedTwExternalInputs) (inputReturns : KNTWbdtw_4_1) (inputCrosses : KNTWbdtw_8_1)
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (E : DrawnCylindricalPortion P)
    (hsize : cylinderBlockCount t ^ (S.ncard + 1) * S.ncard.factorial ≤ m) :
    IsTwoApex G ∨
      ∃ (A : Set V) (R : CylindricalPortion G A (cylinderBlockCount t) t),
        A ⊆ S ∧ A.ncard = 2 ∧
        (∀ i, (⋃ j, (R.cycle i).bag j) = univ) ∧
        ∀ i v, v ∈ A → ∃ x ∈ (R.layer i).verts, G.Adj x v := by
  rcases P.homogenised_grouped_or_two_apex ext inputReturns inputCrosses hG hfree E hsize with
    h | ⟨A, R, hA, hs, cover, sees⟩
  · exact Or.inl h
  · by_cases h : 3 ≤ A.ncard
    · exact (hfree (R.hasK7Minor_of_three_contacts le_rfl h cover sees)).elim
    · exact Or.inr ⟨A, R, hA, by omega, cover, sees⟩

end Paper2.CylindricalPortion
