module

public import Paper2.Surfaces.ArrangementLocalisation

/-! The separation lift from the linked-cell torso to the segregation. -/

@[expose] public section

namespace Paper2.Surfaces.ApexSegregation

open SimpleGraph Set

variable {V I : Type} {G : SimpleGraph V} {A : Set V}
  (S : ApexSegregation G A I) (ordinary : Set I)

/-- The torso keeps all boundary labels and every vertex in a
nonordinary society. -/
def torsoVertices : Set V :=
  (⋃ i, S.boundary i) ∪ ⋃ i : {i // i ∉ ordinary}, (S.society i.val).verts

/-- Complete ordinary boundaries while retaining the original edges of
all nonordinary societies. -/
def torso : SimpleGraph (S.torsoVertices ordinary) := fromRel fun x y =>
  (∃ i ∈ ordinary, x.val ∈ S.boundary i ∧ y.val ∈ S.boundary i) ∨
    ∃ i ∉ ordinary, (S.society i).Adj x.val y.val

/-- Every boundary vertex is a torso vertex. -/
theorem boundary_subset_torsoVertices (i : I) : S.boundary i ⊆ S.torsoVertices ordinary :=
  fun _ hx => Or.inl (mem_iUnion.mpr ⟨i,hx⟩)

/-- Every vertex of a nonordinary society is a torso vertex. -/
theorem society_subset_torsoVertices {i : I} (hi : i ∉ ordinary) :
    (S.society i).verts ⊆ S.torsoVertices ordinary :=
  fun _ hx => Or.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩)

/-- An ordinary society meets the torso only on its own boundary. -/
theorem ordinary_torso_vertex_mem_boundary {i : I} (hi : i ∈ ordinary) {x : V}
    (hx : x ∈ (S.society i).verts) (hxT : x ∈ S.torsoVertices ordinary) : x ∈ S.boundary i := by
  rcases hxT with hxT | hxT
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hxT
    by_cases h : i = j
    · exact h.symm ▸ hj
    · exact S.shared h ⟨hx,S.boundary_subset j hj⟩
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hxT
    have hne : i ≠ j.val := fun h => j.property (h ▸ hi)
    exact S.shared hne ⟨hx,hj⟩

/-- No torso vertex is an apex. -/
theorem torsoVertices_disjoint : Disjoint (S.torsoVertices ordinary) A := by
  refine Set.disjoint_left.mpr ?_
  intro x hx ha
  rcases hx with hx | hx
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact Set.disjoint_left.mp (S.verts_outside i) (S.boundary_subset i hi) ha
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact Set.disjoint_left.mp (S.verts_outside i.val) hi ha

/-- A separation of the linked-cell torso lifts with exactly the same
separator. The interior of each ordinary society stays together. If
that society has a boundary vertex in a strict shore, the interior is
assigned to that shore. -/
theorem lift_torso_separation
    (hCover : ∀ x ∉ A, ∃ i, x ∈ (S.society i).verts)
    {L R : Set (S.torsoVertices ordinary)} (hUnion : L ∪ R = univ)
    (hSep : ∀ ⦃x y⦄, x ∈ L \ R → y ∈ R \ L → ¬ (S.torso ordinary).Adj x y) :
    ∃ L' R' : Set V, L' ∪ R' = Aᶜ ∧ L' ∩ R' = Subtype.val '' (L ∩ R) ∧
      (Subtype.val ⁻¹' L' : Set (S.torsoVertices ordinary)) = L ∧
      (Subtype.val ⁻¹' R' : Set (S.torsoVertices ordinary)) = R ∧
      (∀ ⦃x y⦄, x ∈ L' \ R' → y ∈ R' \ L' → ¬ G.Adj x y) ∧
      (∀ i ∈ ordinary, ((S.society i).verts \ S.torsoVertices ordinary) ⊆ L' ∨
        ((S.society i).verts \ S.torsoVertices ordinary) ⊆ R') ∧
      (∀ i ∈ ordinary, ∀ x ∈ L \ R, x.val ∈ S.boundary i →
        ((S.society i).verts \ S.torsoVertices ordinary) ⊆ L') ∧
      (∀ i ∈ ordinary, ∀ x ∈ R \ L, x.val ∈ S.boundary i →
        ((S.society i).verts \ S.torsoVertices ordinary) ⊆ R') := by
  classical
  let W := S.torsoVertices ordinary
  let right i := ∃ x : W, x ∈ R \ L ∧ x.val ∈ S.boundary i
  let X i := (S.society i).verts \ W
  let L' := Subtype.val '' L ∪ ⋃ i : {i // i ∈ ordinary ∧ ¬ right i}, X i.val
  let R' := Subtype.val '' R ∪ ⋃ i : {i // i ∈ ordinary ∧ right i}, X i.val
  have hBoundaryLeft {i : I} (hi : i ∈ ordinary) {u : W} (hu : u ∈ L \ R)
      (huB : u.val ∈ S.boundary i) : ¬ right i := by
    rintro ⟨v,hv,hvB⟩
    have hne : u ≠ v := fun h => hv.2 (h ▸ hu.1)
    exact hSep hu hv ⟨hne,Or.inl (Or.inl ⟨i,hi,huB,hvB⟩)⟩
  have hInsideLeft {i : I} (hi : i ∈ ordinary) (hn : ¬ right i) : X i ⊆ L' :=
    fun _ hx => Or.inr (mem_iUnion.mpr ⟨⟨i,hi,hn⟩,hx⟩)
  have hInsideRight {i : I} (hi : i ∈ ordinary) (hr : right i) : X i ⊆ R' :=
    fun _ hx => Or.inr (mem_iUnion.mpr ⟨⟨i,hi,hr⟩,hx⟩)
  have hOwner {i j : I} {x : V} (hx : x ∉ W)
      (hi : x ∈ (S.society i).verts) (hj : x ∈ (S.society j).verts) : i = j := by
    by_contra hne
    exact hx (S.boundary_subset_torsoVertices ordinary i (S.shared hne ⟨hi,hj⟩))
  have hL (x : W) : x.val ∈ L' ↔ x ∈ L := by
    constructor
    · rintro (⟨y,hy,he⟩ | h)
      · exact (Subtype.ext he : y = x) ▸ hy
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact (hi.2 x.property).elim
    · exact fun h => Or.inl ⟨x,h,rfl⟩
  have hR (x : W) : x.val ∈ R' ↔ x ∈ R := by
    constructor
    · rintro (⟨y,hy,he⟩ | h)
      · exact (Subtype.ext he : y = x) ▸ hy
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact (hi.2 x.property).elim
    · exact fun h => Or.inl ⟨x,h,rfl⟩
  have hInA {K : Set W} {C : Set I} {x : V}
      (hx : x ∈ Subtype.val '' K ∪ ⋃ i : C, X i.val) : x ∉ A := by
    rintro ha
    rcases hx with ⟨y,_,rfl⟩ | hx
    · exact Set.disjoint_left.mp (S.torsoVertices_disjoint ordinary) y.property ha
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact Set.disjoint_left.mp (S.verts_outside i.val) hi.1 ha
  refine ⟨L',R',?_,?_,Set.ext hL,Set.ext hR,?_,?_,?_,?_⟩
  · refine subset_antisymm (fun x hx => ?_) ?_
    · exact hx.elim hInA hInA
    · intro x hx
      by_cases hW : x ∈ W
      · let x' : W := ⟨x,hW⟩
        rcases (hUnion.symm ▸ mem_univ x' : x' ∈ L ∪ R) with h | h
        · exact Or.inl ((hL x').mpr h)
        · exact Or.inr ((hR x').mpr h)
      · obtain ⟨i,hi⟩ := hCover x hx
        have ho : i ∈ ordinary := by
          by_contra hn
          exact hW (S.society_subset_torsoVertices ordinary hn hi)
        by_cases hr : right i
        · exact Or.inr (hInsideRight ho hr ⟨hi,hW⟩)
        · exact Or.inl (hInsideLeft ho hr ⟨hi,hW⟩)
  · refine subset_antisymm ?_ ?_
    · rintro x ⟨hxL,hxR⟩
      by_cases hW : x ∈ W
      · let x' : W := ⟨x,hW⟩
        exact ⟨x',⟨(hL x').mp hxL,(hR x').mp hxR⟩,rfl⟩
      · rcases hxL with ⟨y,_,rfl⟩ | hxL
        · exact (hW y.property).elim
        rcases hxR with ⟨y,_,rfl⟩ | hxR
        · exact (hW y.property).elim
        obtain ⟨i,hi⟩ := mem_iUnion.mp hxL
        obtain ⟨j,hj⟩ := mem_iUnion.mp hxR
        exact (i.property.2 ((hOwner hW hi.1 hj.1).symm ▸ j.property.2)).elim
    · rintro _ ⟨x,⟨hxL,hxR⟩,rfl⟩
      exact ⟨(hL x).mpr hxL,(hR x).mpr hxR⟩
  · intro x y hx hy he
    obtain ⟨i,hi⟩ := S.cover (hInA hx.1) (hInA hy.1) he
    have hxi := (S.society i).edge_vert hi
    have hyi := (S.society i).edge_vert ((S.society i).symm.symm _ _ hi)
    by_cases ho : i ∈ ordinary
    · have hLeft : ¬ right i := by
        by_cases hxW : x ∈ W
        · let u : W := ⟨x,hxW⟩
          have hu : u ∈ L \ R := ⟨(hL u).mp hx.1,fun h => hx.2 ((hR u).mpr h)⟩
          have huB := S.ordinary_torso_vertex_mem_boundary ordinary ho hxi hxW
          exact hBoundaryLeft ho hu huB
        · rcases hx.1 with ⟨v,_,rfl⟩ | hxL
          · exact (hxW v.property).elim
          · obtain ⟨j,hj⟩ := mem_iUnion.mp hxL
            exact (hOwner hxW hj.1 hxi) ▸ j.property.2
      apply hLeft
      by_cases hyW : y ∈ W
      · let v : W := ⟨y,hyW⟩
        exact ⟨v,⟨(hR v).mp hy.1,fun h => hy.2 ((hL v).mpr h)⟩,
          S.ordinary_torso_vertex_mem_boundary ordinary ho hyi hyW⟩
      · rcases hy.1 with ⟨v,_,rfl⟩ | hyR
        · exact (hyW v.property).elim
        · obtain ⟨j,hj⟩ := mem_iUnion.mp hyR
          exact (hOwner hyW hj.1 hyi) ▸ j.property.2
    · let u : W := ⟨x,S.society_subset_torsoVertices ordinary ho hxi⟩
      let v : W := ⟨y,S.society_subset_torsoVertices ordinary ho hyi⟩
      exact hSep ⟨(hL u).mp hx.1,fun h => hx.2 ((hR u).mpr h)⟩
        ⟨(hR v).mp hy.1,fun h => hy.2 ((hL v).mpr h)⟩
        ⟨fun h => he.ne (congrArg (fun w : W => w.val) h),Or.inl (Or.inr ⟨i,ho,hi⟩)⟩
  · intro i ho
    by_cases hr : right i
    · exact Or.inr (hInsideRight ho hr)
    · exact Or.inl (hInsideLeft ho hr)
  · intro i hi x hx hxB
    exact hInsideLeft hi (hBoundaryLeft hi hx hxB)
  · intro i hi x hx hxB
    exact hInsideRight hi ⟨x,hx,hxB⟩

end Paper2.Surfaces.ApexSegregation
