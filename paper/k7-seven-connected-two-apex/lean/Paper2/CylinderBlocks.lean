module

public import Paper2.CylinderAmalgamation

/-! Amalgamate the consecutive nonempty blocks of cylinder layers. -/

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S : Set V} {m k t : ℕ}

/-- Cuts partitioning all the layers of a portion into consecutive
nonempty blocks. -/
structure CylinderCuts (m k : ℕ) where
  cut : Fin (k + 1) → ℕ
  strict : StrictMono cut
  first : cut 0 = 0
  last : cut (Fin.last k) = m

namespace CylinderCuts

variable (C : CylinderCuts m k) (P : CylindricalPortion G S m t)

theorem bounded (i : Fin (k + 1)) : C.cut i ≤ m :=
  (C.strict.monotone (Fin.le_last i)).trans_eq C.last

def length (i : Fin k) : ℕ := C.cut i.succ - C.cut i.castSucc

theorem block_pos (i : Fin k) : 0 < C.length i := by
  unfold length
  exact Nat.sub_pos_of_lt (C.strict i.castSucc_lt_succ)

theorem block_end (i : Fin k) : C.cut i.castSucc + C.length i = C.cut i.succ :=
  Nat.add_sub_of_le (C.strict.monotone i.castSucc_le_succ)

def endpoint (i : Fin (k + 1)) : Fin (m + 1) := ⟨C.cut i, Nat.lt_succ_of_le (C.bounded i)⟩

theorem endpoint_injective : Function.Injective C.endpoint :=
  fun _ _ he => C.strict.injective (congrArg Fin.val he)

def block (i : Fin k) : CylindricalPortion G S (C.length i) t :=
  P.slice (a := C.cut i.castSucc) ((C.block_end i).trans_le (C.bounded i.succ))
    (C.block_pos i) Set.Subset.rfl (fun _ _ _ hs _ => hs)

theorem block_left (i : Fin k) : (C.block P i).portal 0 = P.portal (C.endpoint i.castSucc) := rfl

theorem block_right (i : Fin k) :
    (C.block P i).portal (Fin.last (C.length i)) = P.portal (C.endpoint i.succ) := by
  apply congrArg P.portal
  exact Fin.ext (C.block_end i)

theorem block_verts {i : Fin k} {x : V} :
    x ∈ (C.block P i).core.verts ↔
      ∃ j : Fin m, C.cut i.castSucc ≤ j.val ∧ j.val < C.cut i.succ ∧ x ∈ (P.layer j).verts := by
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := (C.block P i).vertex_in_layer.mp hx
    let l := CylindricalPortion.sliceLayer (a := C.cut i.castSucc) ((C.block_end i).trans_le (C.bounded i.succ)) j
    have hj' := j.isLt
    refine ⟨l, Nat.le_add_right _ _, ?_, hj⟩
    change C.cut i.castSucc + j.val < C.cut i.succ
    rw [← C.block_end i]
    omega
  · rintro ⟨j, hl, hr, hj⟩
    have hr' : j.val < C.cut i.castSucc + C.length i := (C.block_end i).symm ▸ hr
    let l : Fin (C.length i) := ⟨j.val - C.cut i.castSucc, by omega⟩
    have he : CylindricalPortion.sliceLayer (a := C.cut i.castSucc)
        ((C.block_end i).trans_le (C.bounded i.succ)) l = j :=
      Fin.ext (by change C.cut i.castSucc + (j.val - C.cut i.castSucc) = j.val; omega)
    refine (C.block P i).vertex_in_layer.mpr ⟨l, ?_⟩
    change x ∈ (P.layer (CylindricalPortion.sliceLayer (a := C.cut i.castSucc)
      ((C.block_end i).trans_le (C.bounded i.succ)) l)).verts
    rwa [he]

theorem layer_le_block {i : Fin k} {j : Fin m}
    (hl : C.cut i.castSucc ≤ j.val) (hr : j.val < C.cut i.succ) :
    P.layer j ≤ (C.block P i).core := by
  have hr' : j.val < C.cut i.castSucc + C.length i := (C.block_end i).symm ▸ hr
  let l : Fin (C.length i) := ⟨j.val - C.cut i.castSucc, by omega⟩
  have he : CylindricalPortion.sliceLayer (a := C.cut i.castSucc)
      ((C.block_end i).trans_le (C.bounded i.succ)) l = j :=
    Fin.ext (by change C.cut i.castSucc + (j.val - C.cut i.castSucc) = j.val; omega)
  exact he ▸ le_iSup (C.block P i).layer l

theorem core_eq : (⨆ i, (C.block P i).core) = P.core := by
  apply le_antisymm
  · exact iSup_le (fun i => P.sliceCore_le _)
  · apply iSup_le
    intro j
    have hl : C.cut 0 ≤ j.val := C.first.symm ▸ Nat.zero_le _
    have hr : j.val < C.cut (Fin.last k) := C.last.symm ▸ j.isLt
    obtain ⟨i, h₁, h₂⟩ := CylindricalPortion.exists_block_containing hl hr
    exact (C.layer_le_block P h₁ h₂).trans (le_iSup (fun i => (C.block P i).core) i)

theorem consecutive {i j : Fin k} (he : i.succ = j.castSucc) :
    (C.block P i).core.verts ∩ (C.block P j).core.verts = range (P.portal (C.endpoint i.succ)) := by
  ext x
  constructor
  · rintro ⟨hi, hj⟩
    obtain ⟨u, hu₁, hu₂, hu⟩ := (C.block_verts P).mp hi
    obtain ⟨v, hv₁, hv₂, hv⟩ := (C.block_verts P).mp hj
    have eq : C.cut i.succ = C.cut j.castSucc := congrArg C.cut he
    obtain ⟨hiq, hx⟩ := P.layer_overlap_of_lt (show u.val < v.val by omega) hu hv
    have hyp := congrArg Fin.val hiq
    change u.val + 1 = v.val at hyp
    have hport : u.succ = C.endpoint i.succ := Fin.ext (by
      change u.val + 1 = C.cut i.succ
      omega)
    exact hport ▸ hx
  · intro hx
    refine ⟨(C.block P i).portal_subset_core (Fin.last (C.length i)) ?_,
      (C.block P j).portal_subset_core 0 ?_⟩
    · rwa [C.block_right P]
    · rwa [C.block_left P, ← he]

theorem separated {i j : Fin k} (he : i.succ < j.castSucc) :
    Disjoint (C.block P i).core.verts (C.block P j).core.verts := by
  rw [Set.disjoint_left]
  intro x hi hj
  obtain ⟨u, hu₁, hu₂, hu⟩ := (C.block_verts P).mp hi
  obtain ⟨v, hv₁, hv₂, hv⟩ := (C.block_verts P).mp hj
  have hlt := C.strict he
  apply Set.disjoint_left.mp (P.separated u v ?_) hu hv
  change u.val + 1 < v.val
  omega

open Classical in
/-- Merge all layers in each block, keeping the full exterior and the
chosen cut portals. The covering cycle models retain every contact. -/
noncomputable def grouped [Finite V] (hk : 0 < k) : CylindricalPortion G S k t where
  length_pos := hk
  circumference := P.circumference
  portal i := P.portal (C.endpoint i)
  disjoint_portals _ _ he := P.disjoint_portals (C.endpoint_injective.ne he)
  layer i := (C.block P i).core
  connected i := (C.block P i).core_connected
  left_portal i := by
    rw [← C.block_left P]
    exact (C.block P i).portal_subset_core 0
  right_portal i := by
    rw [← C.block_right P]
    exact (C.block P i).portal_subset_core _
  consecutive i j he := C.consecutive P he
  separated i j he := C.separated P he
  exterior := P.exterior
  union_deleted := by rw [C.core_eq P]; exact P.union_deleted
  exterior_portals := by
    rw [C.core_eq P]
    have h₀ : C.endpoint 0 = 0 := Fin.ext C.first
    have h₁ : C.endpoint (Fin.last k) = Fin.last m := Fin.ext C.last
    rw [h₀, h₁]
    exact P.exterior_portals
  cycle i := (C.block P i).core_covering_cycle.choose
  cycle_left i j := by
    have he : (⟨P.portal (C.endpoint i.castSucc) j, by
        rw [← C.block_left P]
        exact (C.block P i).portal_subset_core 0 ⟨j, rfl⟩⟩ : (C.block P i).core.verts) =
      ⟨(C.block P i).portal 0 j, (C.block P i).portal_subset_core 0 ⟨j, rfl⟩⟩ :=
      Subtype.ext (congrArg (fun f : Fin t ↪ V => f j) (C.block_left P i).symm)
    exact he.symm ▸ ((C.block P i).core_covering_cycle.choose_spec.1 j)
  cycle_right i j := by
    have he : (⟨P.portal (C.endpoint i.succ) j, by
        rw [← C.block_right P]
        exact (C.block P i).portal_subset_core _ ⟨j, rfl⟩⟩ : (C.block P i).core.verts) =
      ⟨(C.block P i).portal (Fin.last (C.length i)) j, (C.block P i).portal_subset_core _ ⟨j, rfl⟩⟩ :=
      Subtype.ext (congrArg (fun f : Fin t ↪ V => f j) (C.block_right P i).symm)
    exact he.symm ▸ ((C.block P i).core_covering_cycle.choose_spec.2.1 j)

theorem grouped_cycle_covers [Finite V] (hk : 0 < k) (i : Fin k) :
    (⋃ j, ((C.grouped P hk).cycle i).bag j) = univ :=
  (C.block P i).core_covering_cycle.choose_spec.2.2

end CylinderCuts
end Paper2
