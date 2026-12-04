module

public import Paper2.CylinderCrossRoutes

/-! Both conclusions of Theorem 5.3 for actual cylindrical portions. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set CylinderRotation

variable {V : Type} {G : SimpleGraph V} {S : Set V} {m t r : ℕ}

private def reverseRing (v : CylinderCoordinate (r + 1) t) : CylinderCoordinate (r + 1) t :=
  cell (ofLex v).1.rev (ofLex v).2

private theorem reverseRing_injective : Function.Injective (@reverseRing r t) := by
  intro u v he
  apply ofLex.injective
  apply Prod.ext
  · exact Fin.rev_injective (congrArg (fun x => (ofLex x).1) he)
  · exact congrArg (fun x => (ofLex x).2) he

private theorem reverseRing_adj {u v : CylinderCoordinate (r + 1) t}
    (he : (ringGrid (r + 1) t).Adj u v) :
    (ringGrid (r + 1) t).Adj (reverseRing u) (reverseRing v) := by
  rcases he with ⟨he, hc⟩ | ⟨he, link⟩
  · exact Or.inl ⟨congrArg Fin.rev he, hc⟩
  · refine Or.inr ⟨he, ?_⟩
    change (ofLex u).1.rev.val + 1 = (ofLex v).1.rev.val ∨
      (ofLex v).1.rev.val + 1 = (ofLex u).1.rev.val
    rw [Fin.val_rev, Fin.val_rev]
    have hu := (ofLex u).1.isLt
    have hv := (ofLex v).1.isLt
    omega

private def reverseGridModel (M : MinorModel (ringGrid (r + 1) t) G) :
    MinorModel (ringGrid (r + 1) t) G where
  bag i := M.bag (reverseRing i)
  connected i := M.connected (reverseRing i)
  disjoint _ _ h := M.disjoint (reverseRing_injective.ne h)
  contact _ _ he := M.contact (reverseRing_adj he)

private theorem reverseRing_first (j : Fin t) :
    reverseRing (cell (0 : Fin (r + 1)) j) = cell (Fin.last r) j := by
  apply congrArg (fun i => cell i j)
  apply Fin.ext
  change (0 : Fin (r + 1)).rev.val = (Fin.last r).val
  simp

private theorem halfCylinder_length (h : cylinderBlockCount t ≤ m) :
    2 * (2 * t ^ 2 + 8 * (4 * (t - 1)) + 2) + 1 ≤ m / 2 := by
  apply Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr
  refine le_trans ?_ h
  unfold cylinderBlockCount
  nlinarith [Nat.sub_le t 1, Nat.zero_le t, Nat.zero_le (t ^ 2), Nat.zero_le (t ^ 3)]

namespace CylindricalPortion.MiddleShorePair

variable (P : CylindricalPortion G S m t) (C : CylinderCuts m 2)

private theorem block_contacts (contacts : ∀ i v, v ∈ S → ∃ x ∈ (P.layer i).verts, G.Adj x v)
    (j : Fin 2) : ∀ i v, v ∈ S → ∃ x ∈ ((C.block P j).layer i).verts, G.Adj x v := by
  intro i v hv
  exact contacts _ v hv

/-- Either actual middle-shore cross faces a marked half of the original cylinder. -/
theorem hasK7Minor_of_middle_cross [Finite V] (D : MiddleShorePair (C.grouped P (by decide)))
    (hC : C.cut 1 = m / 2)
    (hG : IsSevenConnected G) (hS : S.ncard = 2) (hlen : cylinderBlockCount t ≤ m)
    (contacts : ∀ i v, v ∈ S → ∃ x ∈ (P.layer i).verts, G.Adj x v)
    (hcross : D.leftSociety.HasCross ∨ D.rightSociety.HasCross) : HasK7Minor G := by
  classical
  let Q := C.grouped P (by decide)
  let r := 2 * t ^ 2 + 8 * (4 * (t - 1)) + 2
  have hn : 2 * r + 1 ≤ m / 2 := halfCylinder_length hlen
  have ht := D.circumference_ge_five hG hS.le
  have hleft : 2 * r + 1 ≤ C.length (0 : Fin 2) := by
    change 2 * r + 1 ≤ C.cut 1 - C.cut 0
    rw [C.first, hC, Nat.sub_zero]
    exact hn
  have hright : 2 * r + 1 ≤ C.length (1 : Fin 2) := by
    change 2 * r + 1 ≤ C.cut (Fin.last 2) - C.cut 1
    rw [C.last, hC]
    omega
  let := Fintype.ofFinite S
  let iso : Fin 2 ≃ S := (Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard S).trans hS)).symm
  let apex : Fin 2 ↪ V := ⟨fun i => (iso i).val, fun _ _ h => iso.injective (Subtype.ext h)⟩
  have hapex (i : Fin 2) : apex i ∈ S := (iso i).property
  have matchLeft : (C.block P 0).portal (Fin.last (C.length 0)) = Q.portal 1 := C.block_right P 0
  have matchRight : (C.block P 1).portal 0 = Q.portal 1 := C.block_left P 1
  rcases hcross with hL | hR
  · let f : (delete G S).induce D.leftVertices →g G :=
      ⟨fun x => x.val.val, fun he => he⟩
    obtain ⟨X⟩ := DiscSociety.lift_cross _ hL f (Subtype.val_injective.comp Subtype.val_injective)
      (Q.portal 1) (fun _ => rfl) D.left.verts (fun x => x.property)
    obtain ⟨M, hfirst, -, hcore, sees⟩ :=
      (C.block P 1).marked_grid_with_end_portals hright (block_contacts P C contacts 1)
    exact CylinderContact.hasK7Minor_of_marked_cross X ht (by dsimp [r]; omega)
      M (fun j => matchRight ▸ hfirst j) (fun j _ hx => D.right_contains.1 (hcore j hx))
      (fun _ hx => D.meet ▸ hx) (by
        apply Set.disjoint_left.mpr
        intro x hx hs
        exact D.right_le.1 hx hs) (by
        apply Set.disjoint_left.mpr
        intro x hx hs
        exact D.left_le.1 hx hs) apex hapex
      (fun i j => by
        obtain ⟨k, x, hx, he⟩ := sees i (apex j) (hapex j)
        exact ⟨k, x, hx, he.symm⟩)
  · let f : (delete G S).induce D.rightVertices →g G :=
      ⟨fun x => x.val.val, fun he => he⟩
    obtain ⟨X⟩ := DiscSociety.lift_cross _ hR f (Subtype.val_injective.comp Subtype.val_injective)
      (Q.portal 1) (fun _ => rfl) D.right.verts (fun x => x.property)
    obtain ⟨M, -, hlast, hcore, sees⟩ :=
      (C.block P 0).marked_grid_with_end_portals hleft (block_contacts P C contacts 0)
    refine CylinderContact.hasK7Minor_of_marked_cross X ht (by dsimp [r]; omega)
      (reverseGridModel M) ?_ (fun j _ hx => D.left_contains.1 (hcore (reverseRing j) hx))
      (fun _ hx => D.meet ▸ And.intro hx.2 hx.1) (by
        apply Set.disjoint_left.mpr
        intro x hx hs
        exact D.left_le.1 hx hs) (by
        apply Set.disjoint_left.mpr
        intro x hx hs
        exact D.right_le.1 hx hs) apex hapex ?_
    · intro j
      change Q.portal 1 j ∈ M.bag (reverseRing (cell 0 j))
      rw [reverseRing_first, ← matchLeft]
      exact hlast j
    · intro i j
      obtain ⟨k, x, hx, he⟩ := sees i.rev (apex j) (hapex j)
      exact ⟨k, x, hx, he.symm⟩

end CylindricalPortion.MiddleShorePair

/-- Theorem 5.3(2). Two contacts across a long cylindrical portion
force the graph with those two vertices deleted to be planar. -/
theorem theorem_5_3_2 [Finite V] (ext : BoundedTwExternalInputs) (P : CylindricalPortion G S m t)
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (hlen : cylinderBlockCount t ≤ m)
    (hS : S.ncard = 2) (contacts : ∀ i v, v ∈ S → ∃ x ∈ (P.layer i).verts, G.Adj x v) :
    IsPlanar (delete G S) := by
  rcases P.two_contact_planar_or_cross ext hG hfree hlen hS contacts with h | ⟨C, D, hcut, hcross⟩
  · exact h
  · exact (hfree (CylindricalPortion.MiddleShorePair.hasK7Minor_of_middle_cross P C D hcut hG hS hlen
      contacts hcross)).elim

/-- Theorem 5.3(1). A sufficiently long drawn cylinder forces a two-apex graph. -/
theorem theorem_5_3_1 (ext : BoundedTwExternalInputs) : DrawnCylinderConclusion := by
  intro V _ G S m t hG hfree hlen P E
  obtain ⟨E⟩ := E
  rcases P.reduce_drawn_cylinder_to_two ext ext.KNTWbdtw_4_1 ext.KNTWbdtw_8_1 hG hfree E hlen with
    h | ⟨A, Q, -, hA, -, hMarks⟩
  · exact h
  · exact ⟨A, hA.le, theorem_5_3_2 ext Q hG hfree le_rfl hA hMarks⟩

end Paper2
