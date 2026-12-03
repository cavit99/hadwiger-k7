module

public import Paper2.CylinderDegree

/-! Restrictions of a cylindrical portion to an interval of its layers. -/

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S A : Set V} {m t a n : ℕ}

namespace CylindricalPortion

variable (P : CylindricalPortion G S m t)

def sliceLayer (h : a + n ≤ m) (i : Fin n) : Fin m :=
  ⟨a + i.val, by have := i.isLt; omega⟩

def slicePortal (h : a + n ≤ m) (i : Fin (n + 1)) : Fin (m + 1) :=
  ⟨a + i.val, by have := i.isLt; omega⟩

theorem slicePortal_strictMono (h : a + n ≤ m) : StrictMono (slicePortal h) := by
  intro i j he
  exact Nat.add_lt_add_left he _

@[simp] theorem slicePortal_left (h : a + n ≤ m) (i : Fin n) :
    slicePortal h i.castSucc = (sliceLayer h i).castSucc := rfl

@[simp] theorem slicePortal_right (h : a + n ≤ m) (i : Fin n) :
    slicePortal h i.succ = (sliceLayer h i).succ :=
  Fin.ext (Nat.add_succ _ _)

def sliceCore (h : a + n ≤ m) : G.Subgraph := ⨆ i, P.layer (sliceLayer h i)

def sliceBoundary (h : a + n ≤ m) : Set V :=
  range (P.portal (slicePortal h 0)) ∪ range (P.portal (slicePortal h (Fin.last n)))

def sliceInterior (h : a + n ≤ m) : Set V := (P.sliceCore h).verts \ P.sliceBoundary h

theorem sliceCore_le (h : a + n ≤ m) : P.sliceCore h ≤ P.core :=
  iSup_le (fun i => le_iSup P.layer (sliceLayer h i))

theorem sliceBoundary_subset (h : a + n ≤ m) (hn : 0 < n) :
    P.sliceBoundary h ⊆ (P.sliceCore h).verts := by
  let first : Fin n := ⟨0, hn⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have hfirst : (sliceLayer h first).castSucc = slicePortal h 0 := rfl
  have hlast : (sliceLayer h last).succ = slicePortal h (Fin.last n) :=
    Fin.ext (by change a + (n - 1) + 1 = a + n; omega)
  intro x hx
  rcases hx with hx | hx
  · exact (le_iSup (fun i => P.layer (sliceLayer h i)) first).1
      (P.left_portal _ (hfirst.symm ▸ hx))
  · exact (le_iSup (fun i => P.layer (sliceLayer h i)) last).1
      (P.right_portal _ (hlast.symm ▸ hx))

/-- An overlap between differently indexed layers occurs at their shared
portal and forces the indices to be consecutive. -/
theorem layer_overlap_of_lt {i j : Fin m} {x : V} (ho : i.val < j.val)
    (hi : x ∈ (P.layer i).verts) (hj : x ∈ (P.layer j).verts) :
    i.succ = j.castSucc ∧ x ∈ range (P.portal i.succ) := by
  have hn : ¬ i.succ < j.castSucc := fun he => Set.disjoint_left.1 (P.separated i j he) hi hj
  have he : i.succ = j.castSucc := Fin.ext (by
    change ¬ i.val + 1 < j.val at hn
    change i.val + 1 = j.val
    omega)
  refine ⟨he, ?_⟩
  rw [← P.consecutive _ _ he]
  exact ⟨hi, hj⟩

private theorem layer_index_of_slice_interior (h : a + n ≤ m) {x : V}
    (hx : x ∈ P.sliceInterior h) {j : Fin m} (hj : x ∈ (P.layer j).verts) :
    a ≤ j.val ∧ j.val < a + n := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, x ∈ (P.layer (sliceLayer h i)).verts := by
    simpa [sliceCore] using hx.1
  have his : (sliceLayer h i).val = a + i.val := rfl
  have := i.isLt
  constructor
  · by_contra! ho
    obtain ⟨he, hx'⟩ := P.layer_overlap_of_lt (show j.val < (sliceLayer h i).val by omega) hj hi
    have hev := congrArg Fin.val he
    change j.val + 1 = a + i.val at hev
    have hPortal : j.succ = slicePortal h 0 := Fin.ext (by
      change j.val + 1 = a + 0
      omega)
    exact hx.2 (Or.inl (hPortal ▸ hx'))
  · by_contra! ho
    obtain ⟨he, hx'⟩ := P.layer_overlap_of_lt (show (sliceLayer h i).val < j.val by omega) hi hj
    have hev := congrArg Fin.val he
    change a + i.val + 1 = j.val at hev
    have hPortal : (sliceLayer h i).succ = slicePortal h (Fin.last n) := Fin.ext (by
      change a + i.val + 1 = a + n
      omega)
    exact hx.2 (Or.inr (hPortal ▸ hx'))

theorem sliceInterior_subset (h : a + n ≤ m) :
    P.sliceInterior h ⊆ P.interior := by
  intro x hx
  refine ⟨(P.sliceCore_le h).1 hx.1, ?_⟩
  have hm := P.length_pos
  rintro (hl | hr)
  · let i : Fin m := ⟨0, hm⟩
    have hxi := P.left_portal i hl
    have hb := (P.layer_index_of_slice_interior h hx hxi).1
    change a ≤ 0 at hb
    have he : (0 : Fin (m + 1)) = slicePortal h 0 := Fin.ext (by
      change 0 = a + 0
      omega)
    exact hx.2 (Or.inl (he ▸ hl))
  · let i : Fin m := ⟨m - 1, by omega⟩
    have he : i.succ = Fin.last m := Fin.ext (by change m - 1 + 1 = m; omega)
    have hxi := P.right_portal i (he.symm ▸ hr)
    have hb := (P.layer_index_of_slice_interior h hx hxi).2
    change m - 1 < a + n at hb
    have he' : Fin.last m = slicePortal h (Fin.last n) := Fin.ext (by
      change m = a + n
      omega)
    exact hx.2 (Or.inr (he' ▸ hr))

theorem slice_adj_of_interior (h : a + n ≤ m)
    (contacts : ∀ x ∈ P.sliceInterior h, ∀ v ∈ S, G.Adj x v → v ∈ A)
    {x y : V} (hx : x ∈ P.sliceInterior h) (hy : y ∉ A) (hxy : G.Adj x y) :
    (P.sliceCore h).Adj x y := by
  have hyS : y ∉ S := fun hyS => hy (contacts x hx y hyS hxy)
  obtain ⟨j, hj⟩ := P.edge_in_layer.mp (P.adj_in_core_of_not_deleted (P.sliceInterior_subset h hx) hyS hxy)
  obtain ⟨hl, hr⟩ := P.layer_index_of_slice_interior h hx hj.fst_mem
  let i : Fin n := ⟨j.val - a, by omega⟩
  have he : sliceLayer h i = j := Fin.ext (by change a + (j.val - a) = j.val; omega)
  exact Subgraph.iSup_adj.mpr ⟨i, he.symm ▸ hj⟩

/-- Keep a positive contiguous interval of layers, and put the omitted
vertices in the exterior. Only neighbours of the retained interior need
remain deleted. -/
def slice (h : a + n ≤ m) (hn : 0 < n) (hA : A ⊆ S)
    (contacts : ∀ x ∈ P.sliceInterior h, ∀ v ∈ S, G.Adj x v → v ∈ A) :
    CylindricalPortion G A n t where
  length_pos := hn
  circumference := P.circumference
  portal i := P.portal (slicePortal h i)
  disjoint_portals _ _ hne := P.disjoint_portals ((slicePortal_strictMono h).injective.ne hne)
  layer i := P.layer (sliceLayer h i)
  connected i := P.connected _
  left_portal i := by simpa only [slicePortal_left] using P.left_portal (sliceLayer h i)
  right_portal i := by simpa only [slicePortal_right] using P.right_portal (sliceLayer h i)
  consecutive i j he := by
    have hev := congrArg Fin.val he
    have he' : (sliceLayer h i).succ = (sliceLayer h j).castSucc :=
      Fin.ext (by change a + i.val + 1 = a + j.val; change i.val + 1 = j.val at hev; omega)
    simpa only [slicePortal_right] using P.consecutive _ _ he'
  separated i j he := by
    change i.val + 1 < j.val at he
    apply P.separated _ _
    change a + i.val + 1 < a + j.val
    omega
  exterior := (⊤ : G.Subgraph).induce ((P.sliceInterior h)ᶜ ∩ Aᶜ)
  union_deleted := by
    change P.sliceCore h ⊔ (⊤ : G.Subgraph).induce ((P.sliceInterior h)ᶜ ∩ Aᶜ) =
      (⊤ : G.Subgraph).induce Aᶜ
    have safe {x : V} (hx : x ∈ (P.sliceCore h).verts) : x ∉ A :=
      fun hxa => Set.disjoint_left.1 P.core_disjoint_deleted ((P.sliceCore_le h).1 hx) (hA hxa)
    apply le_antisymm
    · apply sup_le
      · exact ⟨fun x hx => safe hx, fun _ _ hx => ⟨safe hx.fst_mem, safe hx.snd_mem, hx.adj_sub⟩⟩
      · exact ⟨fun _ hx => hx.2, fun _ _ hx => ⟨hx.1.2, hx.2.1.2, hx.2.2⟩⟩
    · constructor
      · intro x hx
        by_cases hi : x ∈ P.sliceInterior h
        · exact Or.inl hi.1
        · exact Or.inr ⟨hi, hx⟩
      · intro x y hx
        by_cases hxi : x ∈ P.sliceInterior h
        · exact Or.inl (P.slice_adj_of_interior h contacts hxi hx.2.1 hx.2.2)
        by_cases hyi : y ∈ P.sliceInterior h
        · exact Or.inl ((P.sliceCore h).adj_symm (P.slice_adj_of_interior h contacts hyi hx.1 hx.2.2.symm))
        · exact Or.inr ⟨⟨hxi, hx.1⟩, ⟨hyi, hx.2.1⟩, hx.2.2⟩
  exterior_portals := by
    change (P.sliceCore h).verts ∩ ((P.sliceInterior h)ᶜ ∩ Aᶜ) = P.sliceBoundary h
    ext x
    constructor
    · intro hx
      by_contra he
      exact hx.2.1 ⟨hx.1, he⟩
    · intro hx
      have hc := P.sliceBoundary_subset h hn hx
      exact ⟨hc, fun hi => hi.2 hx,
        fun ha => Set.disjoint_left.1 P.core_disjoint_deleted ((P.sliceCore_le h).1 hc) (hA ha)⟩
  cycle i := P.cycle (sliceLayer h i)
  cycle_left i j := P.cycle_left (sliceLayer h i) j
  cycle_right i j := by
    have eq : (⟨P.portal (slicePortal h i.succ) j, by
        rw [slicePortal_right]
        exact P.right_portal (sliceLayer h i) ⟨j, rfl⟩⟩ : (P.layer (sliceLayer h i)).verts) =
      ⟨P.portal (sliceLayer h i).succ j, P.right_portal (sliceLayer h i) ⟨j, rfl⟩⟩ :=
      Subtype.ext (congrArg (fun c => P.portal c j) (slicePortal_right h i))
    exact eq.symm ▸ P.cycle_right (sliceLayer h i) j

/-- Every omitted layer belongs to the exterior subgraph of the slice. -/
theorem layer_le_slice_exterior (h : a + n ≤ m) (hn : 0 < n) (hA : A ⊆ S)
    (contacts : ∀ x ∈ P.sliceInterior h, ∀ v ∈ S, G.Adj x v → v ∈ A)
    (i : Fin m) (ho : i.val < a ∨ a + n ≤ i.val) :
    P.layer i ≤ (P.slice h hn hA contacts).exterior := by
  have hv {x : V} (hx : x ∈ (P.layer i).verts) : x ∉ P.sliceInterior h ∧ x ∉ A := by
    refine ⟨?_, fun ha => Set.disjoint_left.mp P.core_disjoint_deleted (P.vertex_of_layer i hx) (hA ha)⟩
    intro hxs
    have hindex := P.layer_index_of_slice_interior h hxs hx
    rcases ho with hl | hr
    · exact (not_lt_of_ge hindex.1) hl
    · exact (not_lt_of_ge hr) hindex.2
  exact ⟨fun _ hx => hv hx, fun _ _ he => ⟨hv he.fst_mem, hv he.snd_mem, he.adj_sub⟩⟩

end CylindricalPortion

namespace DrawnCylindricalPortion

variable {P : CylindricalPortion G S m t} (E : DrawnCylindricalPortion P)

def sliceEmbedding (h : a + n ≤ m) :
    HP25.PlaneEmbedding (P.sliceCore h).spanningCoe (P.sliceCore h).verts where
  pt := E.embedding.pt
  line := E.embedding.line
  finite := E.embedding.finite.subset (P.sliceCore_le h).1
  injOn := E.embedding.injOn.mono (P.sliceCore_le h).1
  line_comm := E.embedding.line_comm
  isLine u hu v hv he := E.embedding.isLine u ((P.sliceCore_le h).1 hu)
    v ((P.sliceCore_le h).1 hv) ((P.sliceCore_le h).2 he)
  inter u hu v hv w hw x hx he hf := E.embedding.inter u ((P.sliceCore_le h).1 hu)
    v ((P.sliceCore_le h).1 hv) w ((P.sliceCore_le h).1 hw) x ((P.sliceCore_le h).1 hx)
    ((P.sliceCore_le h).2 he) ((P.sliceCore_le h).2 hf)
  avoid u hu v hv he w hw := E.embedding.avoid u ((P.sliceCore_le h).1 hu)
    v ((P.sliceCore_le h).1 hv) ((P.sliceCore_le h).2 he) w ((P.sliceCore_le h).1 hw)

theorem sliceEmbedding_U_subset (h : a + n ≤ m) : (E.sliceEmbedding h).U ⊆ E.embedding.U := by
  intro z hz
  simp only [HP25.PlaneEmbedding.U, Set.mem_union, Set.mem_image, Set.mem_iUnion] at hz ⊢
  rcases hz with ⟨x, hx, hr⟩ | ⟨u, hu, v, hv, he, hz⟩
  · exact Or.inl ⟨x, (P.sliceCore_le h).1 hx, hr⟩
  · exact Or.inr ⟨u, (P.sliceCore_le h).1 hu, v, (P.sliceCore_le h).1 hv,
      (P.sliceCore_le h).2 he, hz⟩

/-- Restrict a drawing to the selected interval, keeping the same portal
circles and cyclic orders. -/
def slice (h : a + n ≤ m) (hn : 0 < n) (hA : A ⊆ S)
    (contacts : ∀ x ∈ P.sliceInterior h, ∀ v ∈ S, G.Adj x v → v ∈ A) :
    DrawnCylindricalPortion (P.slice h hn hA contacts) where
  radius i := E.radius (CylindricalPortion.slicePortal h i)
  radius_pos i := E.radius_pos _
  radius_order := E.radius_order.comp (CylindricalPortion.slicePortal_strictMono h)
  embedding := E.sliceEmbedding h
  layers i := by
    change P.layerImage E.embedding (CylindricalPortion.sliceLayer h i) ⊆ _
    simpa only [CylindricalPortion.slicePortal_left, CylindricalPortion.slicePortal_right] using
      E.layers (CylindricalPortion.sliceLayer h i)
  cuffs i := by
    apply Set.Subset.antisymm
    · rintro z ⟨hz, hr⟩
      have he : z ∈ E.embedding.U ∩ {z : ℂ | ‖z‖ = E.radius (CylindricalPortion.slicePortal h i)} :=
        ⟨E.sliceEmbedding_U_subset h hz, hr⟩
      rw [E.cuffs] at he
      exact he
    · rintro z ⟨r, rfl⟩
      have hv := (P.slice h hn hA contacts).portal_subset_core i ⟨r, rfl⟩
      refine ⟨Or.inl ⟨_, hv, rfl⟩, ?_⟩
      have he : E.embedding.pt (P.portal (CylindricalPortion.slicePortal h i) r) ∈
          E.embedding.U ∩ {z : ℂ | ‖z‖ = E.radius (CylindricalPortion.slicePortal h i)} := by
        rw [E.cuffs]
        exact ⟨r, rfl⟩
      exact he.2
  portal_order i := E.portal_order _

end DrawnCylindricalPortion
end Paper2
