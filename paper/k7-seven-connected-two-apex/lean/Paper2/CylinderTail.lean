module

public import Paper2.CylinderCaps

/-! The long tails give cap order even when an end vertex lies in the separator. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S : Set V} {m n a t : ℕ}

private theorem walk_stays_in_shore {X A : Set V} {u v : V} (p : G.Walk u v)
    (hu : u ∈ A) (hp : walkVertices p ⊆ X)
    (closed : ∀ ⦃x y⦄, x ∈ X → y ∈ X → x ∈ A → G.Adj x y → y ∈ A) : v ∈ A := by
  induction p with
  | nil => exact hu
  | @cons x y z h p ih =>
    have hs : walkVertices p ⊆ X := fun w hw => hp (List.mem_cons_of_mem x hw)
    have hy := closed (hp (Walk.start_mem_support (.cons h p))) (hs p.start_mem_support) hu h
    exact ih hy hs

namespace CylindricalPortion

/-- Over one full nominated rail avoiding the separator, each earlier
portal can be reached from the left rim and each later portal from the
right rim. The resulting cap-order bound uses distinct portal vertices. -/
theorem slice_shore_orders [Finite V] (P : CylindricalPortion G S m t)
    (h : a + n ≤ m) (hn : 0 < n)
    (Z : Set (P.slice h hn Set.Subset.rfl (fun _ _ _ hv _ => hv)).exterior.verts)
    (C : ExteriorShores (P.slice h hn Set.Subset.rfl (fun _ _ _ hv _ => hv)) Z)
    (hZ : Z.ncard ≤ 1) : a + 1 ≤ C.left.verts.ncard ∧ m - (a + n) + 1 ≤ C.right.verts.ncard := by
  let Q := P.slice h hn Set.Subset.rfl (fun _ _ _ hv _ => hv)
  let z : Set V := Subtype.val '' Z
  let X := Q.exterior.verts \ z
  have hz : z.ncard ≤ 1 := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hZ
  obtain ⟨j, hj⟩ := P.exists_cylinderRail_avoiding z hz
  have layer_sub (i : Fin m) (hi : i.val < a ∨ a + n ≤ i.val) :
      (P.layer i).verts ∩ P.cylinderRail j ⊆ X := fun _ hw =>
    ⟨(P.layer_le_slice_exterior h hn Set.Subset.rfl (fun _ _ _ hv _ => hv) i hi).1 hw.1,
      fun h => Set.disjoint_left.mp hj hw.2 h⟩
  have left_closed {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hL : x ∈ C.left.verts)
      (he : G.Adj x y) : y ∈ C.left.verts := by
    have hE : Q.exterior.Adj x y := ⟨hx.1, hy.1, he⟩
    have h' : (C.left ⊔ C.right).Adj x y := C.covering.symm ▸ hE
    rcases h' with hL' | hR
    · exact hL'.snd_mem
    · have hz' : x ∈ Subtype.val '' Z := C.overlap ▸ And.intro hL hR.fst_mem
      exact (hx.2 hz').elim
  have right_closed {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hR : x ∈ C.right.verts)
      (he : G.Adj x y) : y ∈ C.right.verts := by
    have hE : Q.exterior.Adj x y := ⟨hx.1, hy.1, he⟩
    have h' : (C.left ⊔ C.right).Adj x y := C.covering.symm ▸ hE
    rcases h' with hL | hR'
    · have hz' : x ∈ Subtype.val '' Z := C.overlap ▸ And.intro hL.fst_mem hR
      exact (hx.2 hz').elim
    · exact hR'.snd_mem
  have left_vertex (k : ℕ) (hk : k ≤ a) :
      P.portal ⟨a - k, by omega⟩ j ∈ C.left.verts := by
    induction k with
    | zero => exact C.left_rim ⟨j, rfl⟩
    | succ k ih =>
      let i : Fin m := ⟨a - (k + 1), by omega⟩
      have he : i.succ = ⟨a - k, by omega⟩ := Fin.ext (by change a - (k + 1) + 1 = a - k; omega)
      have hstart : P.portal i.succ j ∈ C.left.verts := he.symm ▸ ih (by omega)
      obtain ⟨p, hp⟩ := P.walk_along_cylinderRail i j
      have hpX : walkVertices p.reverse ⊆ X := by
        intro u hu
        change u ∈ p.reverse.support at hu
        rw [Walk.support_reverse, List.mem_reverse] at hu
        exact layer_sub i (Or.inl (show a - (k + 1) < a by omega)) (hp hu)
      exact walk_stays_in_shore p.reverse hstart hpX (fun _ _ => left_closed)
  have right_vertex (k : ℕ) (hk : a + n + k ≤ m) :
      P.portal ⟨a + n + k, by omega⟩ j ∈ C.right.verts := by
    induction k with
    | zero => exact C.right_rim ⟨j, rfl⟩
    | succ k ih =>
      let i : Fin m := ⟨a + n + k, by omega⟩
      have hstart : P.portal i.castSucc j ∈ C.right.verts := ih (by omega)
      obtain ⟨p, hp⟩ := P.walk_along_cylinderRail i j
      have hpX := hp.trans (layer_sub i (Or.inr (show a + n ≤ a + n + k by omega)))
      exact walk_stays_in_shore p hstart hpX (fun _ _ => right_closed)
  have portal_inj : Function.Injective fun i : Fin (m + 1) => P.portal i j := by
    intro i k he
    by_contra hn
    exact Set.disjoint_left.mp (P.disjoint_portals hn) ⟨j, rfl⟩ ⟨j, he.symm⟩
  let left (k : Fin (a + 1)) : C.left.verts := ⟨P.portal ⟨k.val, by have := k.isLt; omega⟩ j, by
    have := k.isLt
    have he : (⟨a - (a - k.val), by omega⟩ : Fin (m + 1)) = ⟨k.val, by omega⟩ :=
      Fin.ext (by change a - (a - k.val) = k.val; omega)
    exact he ▸ left_vertex (a - k.val) (by omega)⟩
  let right (k : Fin (m - (a + n) + 1)) : C.right.verts := ⟨P.portal ⟨a + n + k.val, by
    have := k.isLt
    omega⟩ j, right_vertex k.val (by have := k.isLt; omega)⟩
  have hl : Function.Injective left := fun i k he =>
    Fin.ext (congrArg (fun (k : Fin (m + 1)) => k.val) (portal_inj (congrArg Subtype.val he)))
  have hr : Function.Injective right := by
    intro i k he
    have h := congrArg Fin.val (portal_inj (congrArg Subtype.val he))
    change a + n + i.val = a + n + k.val at h
    exact Fin.ext (by omega)
  constructor
  · simpa only [Nat.card_fin, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective left hl
  · simpa only [Nat.card_fin, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective right hr

end CylindricalPortion
end Paper2
