module

public import Paper2.CylinderReturns
public import Paper2.ReturnSplitting

/-! The endpoint-allowing Menger separator at the clean block in Case 4. -/

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S : Set V} {t r m : ℕ}

namespace CylindricalPortion

variable (P : CylindricalPortion G S m t)

def exteriorLeft : Set P.exterior.verts := Subtype.val ⁻¹' range (P.portal 0)
def exteriorRight : Set P.exterior.verts := Subtype.val ⁻¹' range (P.portal (Fin.last m))

private theorem exterior_portals_disjoint : Disjoint P.exteriorLeft P.exteriorRight := by
  refine Set.disjoint_left.mpr (fun x hl hr => ?_)
  have hne : (0 : Fin (m + 1)) ≠ Fin.last m := by
    intro he
    have hv := congrArg Fin.val he
    change 0 = m at hv
    have := P.length_pos
    omega
  exact Set.disjoint_left.mp (P.disjoint_portals hne) hl hr

/-- Trim an exterior path to the last departure from the left portal
before its first arrival at the right portal. -/
theorem trim_exterior_path
    (L : PathFromTo P.exterior.coe P.exteriorLeft P.exteriorRight) :
    ∃ u v : Fin t, ∃ p : G.Walk (P.portal 0 u) (P.portal (Fin.last m) v),
      p.IsPath ∧ walkVertices p ⊆ Subtype.val '' walkVertices L.walk ∧
      ∀ x ∈ p.support, x ≠ P.portal 0 u → x ≠ P.portal (Fin.last m) v →
        x ∈ P.exterior.verts \ P.boundary := by
  classical
  let q := L.walk
  let C := P.exteriorLeft ∪ P.exteriorRight
  have hit : ∃ k : ℕ, q.getVert k ∈ P.exteriorRight :=
    ⟨q.length, by simpa [q] using L.last_mem⟩
  let last := Nat.find hit
  have hlast : q.getVert last ∈ P.exteriorRight := Nat.find_spec hit
  have hle : last ≤ q.length := Nat.find_min' hit (by simpa [q] using L.last_mem)
  have hpos : 0 < last := by
    by_contra! hf
    have hz : last = 0 := by omega
    exact Set.disjoint_left.mp P.exterior_portals_disjoint L.first_mem (by simpa [hz, q] using hlast)
  obtain ⟨I, hI₁, hI₂⟩ := ReturnSplit.interval_covers (p := q) C
    (k := last - 1) (by omega)
  have hIf : I.last = last := by
    by_contra hne
    have hb : I.first < last := by omega
    have hf : last < I.last := by omega
    exact I.no_middle hb hf ⟨hle, Or.inr (Or.inr (Or.inr hlast))⟩
  have hIl : q.getVert I.first ∈ P.exteriorLeft := by
    rcases I.marked_first.2 with hz | he | hm
    · simpa [hz, q] using L.first_mem
    · have hn := I.nonempty
      omega
    · refine hm.resolve_right ?_
      exact Nat.find_min hit (by omega)
  obtain ⟨u, hu⟩ := hIl
  obtain ⟨v, hv⟩ := hIf.symm ▸ hlast
  let p := (I.walk.map P.exterior.hom).copy hu.symm hv.symm
  have support : p.support = I.walk.support.map Subtype.val := by
    exact (Walk.support_copy (I.walk.map P.exterior.hom) hu.symm hv.symm).trans
      (Walk.support_map _ _)
  refine ⟨u, v, p, ?_, ?_, ?_⟩
  · exact (Walk.isPath_copy (I.walk.map P.exterior.hom) hu.symm hv.symm).mpr
      ((I.walk_isPath L.isPath).map Subtype.val_injective)
  · intro x hx
    change x ∈ p.support at hx
    rw [support] at hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, rfl, -, -⟩ := I.vertex_position hw
    exact ⟨q.getVert i, q.getVert_mem_support _, rfl⟩
  · intro x hx hux hvx
    rw [support] at hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    refine ⟨w.property, ?_⟩
    have hun := I.interior_unmarked hw (fun he => hux ((congrArg Subtype.val he).trans hu.symm))
      (fun he => hvx ((congrArg Subtype.val he).trans hv.symm))
    exact hun

variable {P : CylindricalPortion G S (2 * r + 1) t}

private theorem returns_of_disjoint_paths
    (h : HasDisjointPaths P.exterior.coe P.exteriorLeft P.exteriorRight 2) :
    Nonempty (ExteriorReturns P) := by
  classical
  obtain ⟨L, hL⟩ := h
  choose l r p hp hsub hout using fun i : Fin 2 => P.trim_exterior_path (L i)
  have hd {i j : Fin 2} (hne : i ≠ j) :
      Disjoint (walkVertices (p i)) (walkVertices (p j)) := by
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨u, hu, rfl⟩ := hsub i hx
    obtain ⟨v, hv, he⟩ := hsub j hy
    exact Set.disjoint_left.mp (hL hne) hu (Subtype.ext he ▸ hv)
  have hl : Function.Injective l := by
    intro i j he
    by_contra hne
    exact Set.disjoint_left.mp (hd hne) (p i).start_mem_support
      (he.symm ▸ (p j).start_mem_support)
  have hr : Function.Injective r := by
    intro i j he
    by_contra hne
    exact Set.disjoint_left.mp (hd hne) (p i).end_mem_support
      (he.symm ▸ (p j).end_mem_support)
  exact ⟨{
    left := ⟨l, hl⟩
    right := ⟨r, hr⟩
    path := p
    isPath := hp
    outside := hout
    disjoint_supports := hd (by decide) }⟩

/-- The endpoint-allowing separator in the exterior of the clean block
has at most one vertex. A separator is permitted to meet either end
portal. -/
theorem clean_exterior_separator [Finite V] (hr : 11 ≤ r) (input : KNTWbdtw_4_1)
    (hfree : ¬ HasK7Minor G) (a : V) (ha : a ∈ S)
    (clean : ∀ x ∈ P.core.verts, G.Adj x a) :
    ∃ Z : Set P.exterior.verts, Z.ncard ≤ 1 ∧
      ∀ L : PathFromTo P.exterior.coe P.exteriorLeft P.exteriorRight,
        ∃ x ∈ L.walk.support, x ∈ Z := by
  by_contra! h
  have paths := Menger.exists_disjointPaths P.exterior.coe P.exteriorLeft P.exteriorRight
    inferInstance 2 (fun Z hZ => by
      by_contra! hc
      obtain ⟨L, hL⟩ := h Z (by omega)
      obtain ⟨x, hx, hxZ⟩ := hZ L
      exact hL x hx hxZ)
  obtain ⟨B⟩ := returns_of_disjoint_paths paths
  exact hfree (B.hasK7Minor_of_clean input hr a ha clean)

/-- The singleton case produces an actual drawn forty-one-layer block
and the endpoint-allowing exterior separator, leaving both long tails. -/
theorem single_apex_separator [Finite V] (P : CylindricalPortion G S m t)
    (ext : BoundedTwExternalInputs) (input : KNTWbdtw_4_1) (hG : IsSevenConnected G)
    (hfree : ¬ HasK7Minor G) (E : DrawnCylindricalPortion P) (a : V) (hS : S = {a})
    (hlen : cylinderBlockCount t ≤ m) :
    let d := t ^ 2 + 3 * t + 4
    ∃ (b : ℕ) (hb : b + 41 ≤ m),
      let Q := P.slice hb (by decide : 0 < 41) (Set.Subset.rfl : S ⊆ S) (fun _ _ _ hv _ => hv)
      d ≤ b ∧ b + 41 + d ≤ m ∧ Nonempty (DrawnCylindricalPortion Q) ∧
        (∀ x ∈ Q.core.verts, G.Adj x a) ∧
        ∃ Z : Set Q.exterior.verts, Z.ncard ≤ 1 ∧
          ∀ L : PathFromTo Q.exterior.coe Q.exteriorLeft Q.exteriorRight,
            ∃ x ∈ L.walk.support, x ∈ Z := by
  obtain ⟨b, h₁, h₂, hcle⟩ := P.exists_clean_apex_block ext hG E a hS hlen
  have hb : b + 41 ≤ m := by omega
  let Q := P.slice hb (by decide : 0 < 41) (Set.Subset.rfl : S ⊆ S) (fun _ _ _ hv _ => hv)
  have clean : ∀ x ∈ Q.core.verts, G.Adj x a := by
    intro x hx
    obtain ⟨i, hi⟩ := Q.vertex_in_layer.mp hx
    change x ∈ (P.layer (sliceLayer hb i)).verts at hi
    have hi' := i.isLt
    apply hcle (sliceLayer hb i) (show b ≤ b + i.val by omega)
      (show b + i.val < b + 41 by omega) x hi
  have ha : a ∈ S := by simp [hS]
  exact ⟨b, hb, h₁, h₂, ⟨E.slice hb (by decide) Set.Subset.rfl (fun _ _ _ hv _ => hv)⟩,
    clean, Q.clean_exterior_separator (r := 20) (by decide) input hfree a ha clean⟩

end CylindricalPortion
end Paper2
