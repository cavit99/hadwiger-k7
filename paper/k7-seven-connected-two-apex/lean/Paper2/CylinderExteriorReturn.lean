module

public import Paper2.CylinderTwoCapSplit

/-! The fifth moving bag supplied by an exterior return in Theorem 5.3. -/

@[expose] public section

namespace Paper2.CylinderContact

open GraphMinor SimpleGraph Set
open CylinderRotation

variable {V : Type} {G : SimpleGraph V} {S : Set V} {m n t : ℕ}

theorem connected_overlap {X Y : Set V} (hX : (G.induce X).Connected)
    (hY : (G.induce Y).Connected) (hit : (X ∩ Y).Nonempty) :
    (G.induce (X ∪ Y)).Connected := by
  obtain ⟨x, hx, hy⟩ := hit
  let xIn := G.induceHomOfLE (show X ⊆ X ∪ Y from Set.subset_union_left)
  let yIn := G.induceHomOfLE (show Y ⊆ X ∪ Y from Set.subset_union_right)
  refine (connected_iff_exists_forall_reachable (G := G.induce (X ∪ Y))).mpr ⟨⟨x, Or.inl hx⟩, ?_⟩
  rintro ⟨y, yh | yh⟩
  · exact (hX.preconnected ⟨x, hx⟩ ⟨y, yh⟩).map xIn.toHom
  · exact (hY.preconnected ⟨x, hy⟩ ⟨y, yh⟩).map yIn.toHom

private theorem orbit_early_ne (i : Fin t) (k : ℕ) (hlo : 0 < k) (hhi : k < t) :
    (nextRail^[k]) i ≠ i := by
  intro he
  have hv := congrArg Fin.val he
  rw [nextRail_iterate_val] at hv
  have hi := i.isLt
  by_cases h : i.val + k < t
  · rw [Nat.mod_eq_of_lt h] at hv
    omega
  · rw [show i.val + k = t + (i.val + k - t) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (show i.val + k - t < t by omega)] at hv
    omega

private def cutRing (i : Fin n) (j : Fin t) : Set (CylinderCoordinate n t) :=
  ringVertices i \ {cell i j}

private theorem cutRing_connected (ht : 3 ≤ t) (i : Fin n) (j : Fin t) :
    ((ringGrid n t).induce (cutRing i j)).Connected := by
  let H := (ringGrid n t).induce (cutRing i j)
  let x (k : ℕ) (h₀ : 0 < k) (ht : k < t) : cutRing i j :=
    ⟨cell i ((nextRail^[k]) j), rfl, fun he =>
      orbit_early_ne j k h₀ ht (congrArg (fun z => (ofLex z).2) (Set.mem_singleton_iff.mp he))⟩
  let base := x 1 (by decide) (by omega)
  have step (k : ℕ) (hk : 0 < k) (ht' : k < t) : H.Reachable base (x k hk ht') := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k = 0
      · subst k
        exact Reachable.rfl
      · have reach := ih (Nat.pos_of_ne_zero h) (by omega)
        apply reach.trans
        apply Adj.reachable
        change (ringGrid n t).Adj (cell i ((nextRail^[k]) j)) (cell i ((nextRail^[k+1]) j))
        rw [Function.iterate_succ_apply']
        exact Or.inl ⟨rfl, nextRail_adj (by omega)⟩
  refine (connected_iff_exists_forall_reachable (G := H)).mpr ⟨base, ?_⟩
  rintro ⟨v, hr, hn⟩
  obtain ⟨k, hk, he⟩ := visits_each_rail j (ofLex v).2
  have hp : 0 < k := by
    by_contra! h
    have h0 : k = 0 := by omega
    subst k
    have eq : v = cell i j := ofLex.injective (Prod.ext hr he.symm)
    exact hn eq
  have hev : cell i ((nextRail^[k]) j) = v := ofLex.injective (Prod.ext hr.symm he)
  exact (Subtype.ext hev : x k hp hk = ⟨v, hr, hn⟩) ▸ step k hp hk

noncomputable def fifthBag (C : MinorModel (clique 4) G) (X : Set V) (i : Fin 5) : Set V :=
  if hi : i.val < 4 then C.bag ⟨i.val, hi⟩ else X

theorem fifthBag_last (C : MinorModel (clique 4) G) (X : Set V) :
    fifthBag C X (Fin.last 4) = X := rfl

theorem fifthBag_castSucc (C : MinorModel (clique 4) G) (X : Set V) (i : Fin 4) :
    fifthBag C X i.castSucc = C.bag i := by
  change (if hi : i.val < 4 then C.bag ⟨i.val, hi⟩ else X) = C.bag i
  exact dite_eq_left i.isLt

noncomputable def complete_fifth (C : MinorModel (clique 4) G) (X : Set V)
    (hX : (G.induce X).Connected) (hD : ∀ i, Disjoint (C.bag i) X)
    (hA : ∀ i, ∃ x ∈ C.bag i, ∃ y ∈ X, G.Adj x y) : MinorModel (clique 5) G where
  bag := fifthBag C X
  connected := by
    intro i
    cases i using Fin.lastCases
    · simpa only [fifthBag_last] using hX
    · rename_i i
      exact (fifthBag_castSucc C X i).symm ▸ C.connected i
  disjoint := by
    intro i j h
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · exact (h rfl).elim
    · simpa only [fifthBag_last, fifthBag_castSucc] using (hD _).symm
    · simpa only [fifthBag_last, fifthBag_castSucc] using hD _
    · simp only [fifthBag_castSucc]
      exact C.disjoint (fun e => h (congrArg Fin.castSucc e))
  contact := by
    intro i j h
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · exact (h rfl).elim
    · obtain ⟨x, hx, y, hy, he⟩ := hA _
      simp only [fifthBag_last, fifthBag_castSucc]
      exact ⟨y, hy, x, hx, he.symm⟩
    · simp only [fifthBag_last, fifthBag_castSucc]
      exact hA _
    · simp only [fifthBag_castSucc]
      exact C.contact (fun e => h (congrArg Fin.castSucc e))

/-- A single exterior return gives the fifth moving bag. Its left arm
uses a rail chosen to miss both apex contacts on the reserved ring. -/
theorem hasK7Minor_of_exterior_return [Finite V] (P : CylindricalPortion G S m t)
    (hlen : cylinderBlockCount t ≤ m) (apex : Fin 2 ↪ V) (hS : range apex = S)
    (contacts : ∀ i v, v ∈ S → ∃ x ∈ (P.layer i).verts, G.Adj x v)
    (ret : PathFromTo P.exterior.coe P.exteriorLeft P.exteriorRight) : HasK7Minor G := by
  classical
  have ht := P.circumference
  let d := 2 * (t - 1)
  let r := 8 + 14 * d
  let n := r + 1
  have hscale : 56 * t + 17 ≤ cylinderBlockCount t := by
    unfold cylinderBlockCount
    simp only [pow_succ, pow_zero, one_mul, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    omega
  have hr : 2 * r + 1 ≤ m := by dsimp [r, d]; omega
  have hn : 8 + 14 * d ≤ n := by dsimp [n, r]; omega
  obtain ⟨M, hrootL, hrootR, hCore, hsees⟩ := P.marked_grid_with_end_portals hr contacts
  have root_in (i : Fin 2) : apex i ∈ S := hS ▸ ⟨i, rfl⟩
  have sees (i : Fin n) (j : Fin 2) : ∃ k, ∃ x ∈ M.bag (cell i k), G.Adj (apex j) x := by
    obtain ⟨k, x, hx, h⟩ := hsees i (apex j) (root_in j)
    exact ⟨k, x, hx, h.symm⟩
  let apex3 (j : Fin 3) := apex ⟨j.val % 2, by omega⟩
  have sees3 (i : Fin n) (j : Fin 3) : ∃ k, ∃ x ∈ M.bag (cell i k), G.Adj (apex3 j) x :=
    sees i ⟨j.val % 2, by omega⟩
  obtain ⟨K, hWin, hMot, hLeft0, hLeft1, hRight0, hRight1⟩ := four_marked_handoff ht hn M apex3 sees3
  obtain ⟨a, b, p, hp, hsub, outside⟩ := P.trim_exterior_path ret
  let r0 : Fin n := ⟨0, by omega⟩
  let r1 : Fin n := ⟨1, by omega⟩
  let r2 : Fin n := ⟨2, by omega⟩
  let rLast := Fin.last r
  obtain ⟨a₀, x₀, hx₀, h₀⟩ := sees r1 0
  obtain ⟨a₁, x₁, hx₁, h₁⟩ := sees r1 1
  have spare : ∃ j : Fin t, j ≠ a₀ ∧ j ≠ a₁ := by
    by_contra! h
    have hsub : (univ : Set (Fin t)) ⊆ {a₀, a₁} := by
      intro j _
      by_cases hj : j = a₀
      · exact Or.inl hj
      · exact Or.inr (h j hj)
    have hcard := Set.ncard_le_ncard hsub
    rw [Set.ncard_univ, Nat.card_fin] at hcard
    have upper := Set.ncard_insert_le a₀ ({a₁} : Set (Fin t))
    rw [Set.ncard_singleton] at upper
    omega
  obtain ⟨j, hj₀, hj₁⟩ := spare
  let gateL := ringVertices (t := t) r0 ∪ {cell r1 j} ∪ ringVertices r2
  let gateR := ringVertices (t := t) rLast
  let Y := cutRing r1 j
  let leftHost := M.liftSet gateL
  let rightHost := M.liftSet gateR
  let fifth := (leftHost ∪ walkVertices p) ∪ rightHost
  let C := K.comp M
  have leftConn : ((ringGrid n t).induce gateL).Connected := by
    have hsingle : ((ringGrid n t).induce ({cell r1 j} : Set (CylinderCoordinate n t))).Connected := by
      refine (connected_iff_exists_forall_reachable
        (G := (ringGrid n t).induce ({cell r1 j} : Set (CylinderCoordinate n t)))).mpr
        ⟨⟨cell r1 j, rfl⟩, ?_⟩
      rintro ⟨x, hx⟩
      have he : (⟨x, hx⟩ : ({cell r1 j} : Set (CylinderCoordinate n t))) = ⟨cell r1 j, rfl⟩ :=
        Subtype.ext (Set.mem_singleton_iff.mp hx)
      rw [he]
    have h01 := (ringGrid n t).connected_induce_union (ringVertices_connected ht r0).preconnected
      hsingle.preconnected (show cell r0 j ∈ ringVertices r0 from rfl)
      (show cell r1 j ∈ ({cell r1 j} : Set (CylinderCoordinate n t)) from rfl)
      (hop (a := r0) (b := r1) rfl j)
    exact (ringGrid n t).connected_induce_union h01.preconnected (ringVertices_connected ht r2).preconnected
      (Or.inr (show cell r1 j ∈ ({cell r1 j} : Set (CylinderCoordinate n t)) from rfl))
      (show cell r2 j ∈ ringVertices r2 from rfl) (hop (a := r1) (b := r2) rfl j)
  have rightConn : ((ringGrid n t).induce gateR).Connected := ringVertices_connected ht rLast
  have hleft : P.portal 0 a ∈ leftHost := ⟨cell r0 a, Or.inl (Or.inl rfl), hrootL a⟩
  have hright : P.portal (Fin.last m) b ∈ rightHost := ⟨cell rLast b, rfl, hrootR b⟩
  have hFifth : (G.induce fifth).Connected := connected_overlap
    (connected_overlap (lift_connected M _ leftConn) p.connected_induce_support ⟨_, hleft, p.start_mem_support⟩)
    (lift_connected M _ rightConn) ⟨_, Or.inr p.end_mem_support, hright⟩
  have ret_off (x : V) (hx : x ∈ walkVertices p) (hCore : x ∈ P.core.verts) :
      x = P.portal 0 a ∨ x = P.portal (Fin.last m) b := by
    by_contra! h
    have he := outside x hx h.1 h.2
    have hu : x ∈ P.boundary := by
      unfold CylindricalPortion.boundary
      rw [← P.exterior_portals]
      exact ⟨hCore, he.1⟩
    exact he.2 hu
  have ret_avoids (x : V) (hx : x ∈ walkVertices p) : x ∉ S := by
    by_cases he : x = P.portal 0 a
    · exact fun hs => Set.disjoint_left.mp P.core_disjoint_deleted (P.portal_subset_core 0 ⟨a, he.symm⟩) hs
    by_cases hf : x = P.portal (Fin.last m) b
    · exact fun hs => Set.disjoint_left.mp P.core_disjoint_deleted (P.portal_subset_core _ ⟨b, hf.symm⟩) hs
    have ext_le : P.exterior ≤ (⊤ : G.Subgraph).induce Sᶜ := P.union_deleted ▸ le_sup_right
    exact ext_le.1 (outside x hx he hf).1
  have ret_disj (W : Set (CylinderCoordinate n t))
      (hW : ∀ x ∈ W, 0 < (ofLex x).1.val ∧ (ofLex x).1.val < r) :
      Disjoint (M.liftSet W) (walkVertices p) := by
    rw [Set.disjoint_left]
    rintro x ⟨v, hv, hx⟩ hy
    obtain ⟨hv₁, hv₂⟩ := hW v hv
    rcases ret_off x hy (hCore v hx) with he | he
    · have hne : v ≠ cell r0 a := fun h => by
        have eq := congrArg (fun z => (ofLex z).1.val) h
        change (ofLex v).1.val = 0 at eq
        omega
      exact Set.disjoint_left.mp (M.disjoint hne) hx (he.symm ▸ hrootL a)
    · have hne : v ≠ cell rLast b := fun h => by
        have eq := congrArg (fun z => (ofLex z).1.val) h
        change (ofLex v).1.val = r at eq
        omega
      exact Set.disjoint_left.mp (M.disjoint hne) hx (he.symm ▸ hrootR b)
  have gate_scope (x : CylinderCoordinate n t) (hx : x ∈ gateL) : (ofLex x).1.val ≤ 2 := by
    rcases hx with (hx | hx) | hx
    · have he : (ofLex x).1 = r0 := hx
      rw [he]
      exact (show 0 ≤ 2 by decide)
    · obtain rfl := Set.mem_singleton_iff.mp hx
      show 1 ≤ 2
      decide
    · have he : (ofLex x).1 = r2 := hx
      rw [he]
  have DLeft (i : Fin 4) : Disjoint (K.bag i) gateL := by
    rw [Set.disjoint_left]
    intro x hx hy
    have h := (hWin i hx).1
    change 3 ≤ (ofLex x).1.val at h
    exact (by omega : ¬ (ofLex x).1.val ≤ 2) (gate_scope x hy)
  have DRight (i : Fin 4) : Disjoint (K.bag i) gateR := by
    rw [Set.disjoint_left]
    intro x hx hy
    have h := (hWin i hx).2
    have he : (ofLex x).1 = rLast := hy
    change (ofLex x).1.val ≤ 7 + 14 * d at h
    rw [he] at h
    change 8 + 14 * d ≤ 7 + 14 * d at h
    omega
  have moving_bounded (i : Fin 4) : ∀ x ∈ K.bag i, 0 < (ofLex x).1.val ∧ (ofLex x).1.val < r := by
    intro x hx
    have hl := (hWin i hx).1
    have hh := (hWin i hx).2
    change 3 ≤ (ofLex x).1.val at hl
    change (ofLex x).1.val ≤ 7 + 14 * d at hh
    dsimp [r]
    omega
  have disjFifth (i : Fin 4) : Disjoint (C.bag i) fifth :=
    ((lift_disjoint M (DLeft i)).union_right (ret_disj _ (moving_bounded i))).union_right
      (lift_disjoint M (DRight i))
  have leftIn (j : Fin t) : M.bag (cell r2 j) ⊆ fifth :=
    fun _ hx => Or.inl (Or.inl ⟨_, Or.inr rfl, hx⟩)
  have rightIn (j : Fin t) : M.bag (cell rLast j) ⊆ fifth :=
    fun _ hx => Or.inr ⟨_, rfl, hx⟩
  have hAttach (i : Fin 4) : ∃ x ∈ C.bag i, ∃ y ∈ fifth, G.Adj x y := by
    let l : Fin n := ⟨3, by omega⟩
    let rEnd : Fin n := ⟨7 + 14 * d, by omega⟩
    have hhopL : r2.val + 1 = l.val := rfl
    have hhopR : rEnd.val + 1 = rLast.val := by change 7 + 14 * d + 1 = 8 + 14 * d; omega
    fin_cases i
    · obtain ⟨x, hx, y, hy, he⟩ := M.contact (hop hhopL (firstRail ht)).symm
      exact ⟨x, ⟨_, hLeft0, hx⟩, y, leftIn _ hy, he⟩
    · obtain ⟨x, hx, y, hy, he⟩ := M.contact (hop hhopL (nextRail (firstRail ht))).symm
      exact ⟨x, ⟨_, hLeft1, hx⟩, y, leftIn _ hy, he⟩
    · obtain ⟨x, hx, y, hy, he⟩ := M.contact (hop hhopR (firstRail ht))
      exact ⟨x, ⟨_, hRight0, hx⟩, y, rightIn _ hy, he⟩
    · obtain ⟨x, hx, y, hy, he⟩ := M.contact (hop hhopR (nextRail (firstRail ht)))
      exact ⟨x, ⟨_, hRight1, hx⟩, y, rightIn _ hy, he⟩
  let F := complete_fifth C fifth hFifth disjFifth hAttach
  have hF_last : F.bag (Fin.last 4) = fifth := fifthBag_last C fifth
  have hF_cast (i : Fin 4) : F.bag i.castSucc = C.bag i := fifthBag_castSucc C fifth i
  let reserve := M.liftSet Y
  have resMoving (i : Fin 4) : Disjoint reserve (C.bag i) := by
    apply lift_disjoint M
    rw [Set.disjoint_left]
    intro x hx h
    have he : (ofLex x).1 = r1 := hx.1
    have hh := (hWin i h).1
    change 3 ≤ (ofLex x).1.val at hh
    rw [he] at hh
    change 3 ≤ 1 at hh
    omega
  have resFifth : Disjoint reserve fifth := by
    have hL : Disjoint Y gateL := by
      rw [Set.disjoint_left]
      intro x hx hy
      rcases hy with (hy | hy) | hy
      · have he : r1 = r0 := hx.1.symm.trans hy
        have ee := congrArg Fin.val he
        change 1 = 0 at ee
        omega
      · exact hx.2 hy
      · have he : r1 = r2 := hx.1.symm.trans hy
        have ee := congrArg Fin.val he
        change 1 = 2 at ee
        omega
    have hR : Disjoint Y gateR := by
      rw [Set.disjoint_left]
      intro x hx hy
      have he : r1 = rLast := hx.1.symm.trans hy
      have ee := congrArg Fin.val he
      change 1 = r at ee
      dsimp [r] at ee
      omega
    have hW (x : CylinderCoordinate n t) (hx : x ∈ Y) : 0 < (ofLex x).1.val ∧ (ofLex x).1.val < r := by
      have he : (ofLex x).1 = r1 := hx.1
      rw [he]
      change 0 < 1 ∧ 1 < r
      dsimp [r]
      omega
    exact ((lift_disjoint M hL).union_right (ret_disj Y hW)).union_right (lift_disjoint M hR)
  have resmark₀ : x₀ ∈ reserve := ⟨_, ⟨rfl, fun h => hj₀ (congrArg (fun z => (ofLex z).2) h.symm)⟩, hx₀⟩
  have resmark₁ : x₁ ∈ reserve := ⟨_, ⟨rfl, fun h => hj₁ (congrArg (fun z => (ofLex z).2) h.symm)⟩, hx₁⟩
  have apex_covers (i : Fin 2) (j : Fin 5) : ∃ x ∈ F.bag j, G.Adj (apex i) x := by
    cases j using Fin.lastCases
    · obtain ⟨k, x, hx, he⟩ := sees r2 i
      rw [hF_last]
      exact ⟨x, leftIn k hx, he⟩
    · have he : apex3 i.castSucc = apex i := congrArg apex (Fin.ext (Nat.mod_eq_of_lt i.isLt))
      rw [hF_cast]
      exact he ▸ hMot i.castSucc _
  have avoidsS (x : V) (hx : x ∈ fifth) : x ∉ S := by
    rcases hx with (⟨v, -, hx⟩ | hx) | ⟨v, -, hx⟩
    · exact fun hs => Set.disjoint_left.mp P.core_disjoint_deleted (hCore v hx) hs
    · exact ret_avoids x hx
    · exact fun hs => Set.disjoint_left.mp P.core_disjoint_deleted (hCore v hx) hs
  have pair_points (p : StationaryPair 2) : p.val.1 = 0 ∧ p.val.2 = 1 := by
    have h := p.property
    change p.val.1.val < p.val.2.val at h
    have h₁ := p.val.1.isLt
    have h₂ := p.val.2.isLt
    have hL : p.val.1.val = 0 := by omega
    have hR : p.val.2.val = 1 := by omega
    exact ⟨Fin.ext hL, Fin.ext hR⟩
  let out : StationaryCompletion G 2 F := {
    root := apex
    support := fun _ => reserve
    connected := fun _ => lift_connected M _ (cutRing_connected ht r1 j)
    disjoint := by
      intro p q h
      exact (h (Subtype.ext (Prod.ext ((pair_points p).1.trans (pair_points q).1.symm)
        ((pair_points p).2.trans (pair_points q).2.symm)))).elim
    avoids_roots := by
      rintro p i ⟨v, -, hv⟩
      exact Set.disjoint_left.mp P.core_disjoint_deleted (hCore v hv) (root_in i)
    avoids_core := by
      intro p i
      cases i using Fin.lastCases
      · rw [hF_last]; exact resFifth
      · rw [hF_cast]; exact resMoving _
    root_avoids_core := by
      intro i j
      cases j using Fin.lastCases
      · rw [hF_last]; exact fun h => avoidsS _ h (root_in i)
      · rw [hF_cast]
        rintro ⟨v, -, h⟩
        exact Set.disjoint_left.mp P.core_disjoint_deleted (hCore v h) (root_in i)
    left_contact := fun p => ⟨x₀, resmark₀, (pair_points p).1.symm ▸ h₀⟩
    right_contact := fun p => ⟨x₁, resmark₁, (pair_points p).2.symm ▸ h₁⟩
    sees_core := apex_covers }
  exact ⟨out.model⟩

end Paper2.CylinderContact

namespace Paper2.CylindricalPortion

open GraphMinor SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S : Set V} {m t : ℕ}

/-- With exactly two contacts, the absence of a seven-clique minor
excludes an exterior return. The graph is planar after deleting the
two contacts unless one middle-portal society contains a cross. -/
theorem two_contact_planar_or_cross [Finite V] (P : CylindricalPortion G S m t)
    (ext : BoundedTwExternalInputs) (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (hlen : cylinderBlockCount t ≤ m) (hS : S.ncard = 2)
    (contacts : ∀ i v, v ∈ S → ∃ x ∈ (P.layer i).verts, G.Adj x v) :
    IsPlanar (delete G S) ∨
      ∃ (C : CylinderCuts m 2) (D : MiddleShorePair (C.grouped P (by decide))),
        C.cut 1 = m / 2 ∧ (D.leftSociety.HasCross ∨ D.rightSociety.HasCross) := by
  let := Fintype.ofFinite S
  let e : Fin 2 ≃ S := (Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard S).trans hS)).symm
  let apex : Fin 2 ↪ V := ⟨fun j => (e j).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  have he : range apex = S := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact (e j).property
    · intro hx
      obtain ⟨j, hj⟩ := e.surjective ⟨x, hx⟩
      exact ⟨j, congrArg Subtype.val hj⟩
  have no : ¬ Nonempty (PathFromTo P.exterior.coe P.exteriorLeft P.exteriorRight) := by
    rintro ⟨ret⟩
    exact hfree (CylinderContact.hasK7Minor_of_exterior_return P hlen apex he contacts ret)
  have hm : 2 ≤ m := by
    have h : 0 < (t + 1) ^ 3 := by positivity
    have ht : 2 ≤ cylinderBlockCount t :=
      (by decide : 2 ≤ 1000).trans (Nat.le_mul_of_pos_right _ h)
    exact ht.trans hlen
  exact P.no_return_planar_or_cross hm hG hS.le ext.KNTWbdtw_2_5 no

end Paper2.CylindricalPortion
