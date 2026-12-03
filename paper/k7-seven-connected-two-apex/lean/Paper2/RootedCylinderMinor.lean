module

public import Paper2.CylinderContacts

/-! The rooted Cartesian-product minor carried by alternating cylinder layers. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S : Set V} {t r m : ℕ}

/-- Coordinates on the cylinder, ordered first by ring and then by rail. -/
abbrev CylinderCoordinate (r t : ℕ) := Lex (Fin r × Fin t)

/-- The Cartesian product of the cyclic rail order and a path on the rings. -/
def ringGrid (r t : ℕ) : SimpleGraph (CylinderCoordinate r t) where
  Adj i j :=
    ((ofLex i).1 = (ofLex j).1 ∧ (railCycle t).Adj (ofLex i).2 (ofLex j).2) ∨
    ((ofLex i).2 = (ofLex j).2 ∧
      ((ofLex i).1.val + 1 = (ofLex j).1.val ∨ (ofLex j).1.val + 1 = (ofLex i).1.val))
  symm := ⟨by
    rintro i j (⟨h, e⟩ | ⟨h, e⟩)
    · exact Or.inl ⟨h.symm, e.symm⟩
    · exact Or.inr ⟨h.symm, e.symm⟩⟩
  loopless := ⟨by
    rintro i (⟨_, e⟩ | ⟨_, e⟩)
    · exact e.ne rfl
    · omega⟩

/-- The cylinder with two end-to-end edges, with distinct endpoints
on each end as in KNTWbdtw Lemma 4.1. -/
def linkedRingGrid (r : ℕ) {t : ℕ} (left right : Fin 2 ↪ Fin t) :
    SimpleGraph (CylinderCoordinate (r + 1) t) where
  Adj i j := (ringGrid (r + 1) t).Adj i j ∨ i ≠ j ∧ ∃ k : Fin 2,
    (i = toLex (0, left k) ∧ j = toLex (Fin.last r, right k)) ∨
      (j = toLex (0, left k) ∧ i = toLex (Fin.last r, right k))
  symm := ⟨by
    rintro i j (he | ⟨hne, k, he⟩)
    · exact Or.inl he.symm
    · exact Or.inr ⟨hne.symm, k, he.symm⟩⟩
  loopless := ⟨by
    rintro i (he | ⟨hne, -⟩)
    · exact he.ne rfl
    · exact hne rfl⟩

/-- KNTWbdtw Lemma 4.1, stated on the exact twelve-ring graph. -/
def KNTWbdtw_4_1 : Prop :=
  ∀ {t : ℕ}, 3 ≤ t → ∀ (left right : Fin 2 ↪ Fin t),
    IsMinor (clique 6) (linkedRingGrid 11 left right)

namespace CylindricalPortion

variable (P : CylindricalPortion G S m t)

private def ringRegion (i : Fin m) (j : Fin t) : Set V :=
  Subtype.val '' (P.cycle i).bag j

private theorem region_mem_layer {i : Fin m} {j : Fin t} {v : V}
    (hv : v ∈ P.ringRegion i j) : v ∈ (P.layer i).verts := by
  obtain ⟨x, -, rfl⟩ := hv
  exact x.2

private theorem left_root_region (i : Fin m) (j : Fin t) :
    P.portal i.castSucc j ∈ P.ringRegion i j :=
  ⟨_, P.cycle_left i j, rfl⟩

private theorem right_root_region (i : Fin m) (j : Fin t) :
    P.portal i.succ j ∈ P.ringRegion i j :=
  ⟨_, P.cycle_right i j, rfl⟩

private theorem ringRegion_connected (i : Fin m) (j : Fin t) : (G.induce (P.ringRegion i j)).Connected := by
  let f : (P.layer i).coe.induce ((P.cycle i).bag j) →g G.induce (P.ringRegion i j) :=
    ⟨fun x => ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩, fun h => (P.layer i).hom.map_adj h⟩
  refine ((P.cycle i).connected j).map f ?_
  rintro ⟨x, y, hy, rfl⟩
  exact ⟨⟨y, hy⟩, rfl⟩

private theorem ringRegion_disjoint {i : Fin m} {j k : Fin t} (h : j ≠ k) :
    Disjoint (P.ringRegion i j) (P.ringRegion i k) := by
  rw [Set.disjoint_left]
  rintro x ⟨y, hy, rfl⟩ ⟨z, hz, he⟩
  exact Set.disjoint_left.mp ((P.cycle i).disjoint h) hy (Subtype.ext he ▸ hz)

private theorem raw_ring_path (i : Fin m) (j : Fin t) :
    ∃ p : G.Walk (P.portal i.castSucc j) (P.portal i.succ j),
      p.IsPath ∧ walkVertices p ⊆ P.ringRegion i j := by
  let x : P.ringRegion i j := ⟨_, P.left_root_region i j⟩
  let y : P.ringRegion i j := ⟨_, P.right_root_region i j⟩
  obtain ⟨p, hp⟩ := (P.ringRegion_connected i j).exists_isPath x y
  let inclusion : G.induce (P.ringRegion i j) →g G := ⟨Subtype.val, fun he => he⟩
  refine ⟨p.map inclusion, hp.map Subtype.val_injective, ?_⟩
  intro v hv
  change v ∈ (p.map inclusion).support at hv
  rw [Walk.support_map] at hv
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
  exact w.2

private theorem root_in_own_region {i : Fin m} {j k : Fin t}
    (h : P.portal i.castSucc k ∈ P.ringRegion i j) : k = j := by
  by_contra hne
  exact Set.disjoint_left.mp (P.ringRegion_disjoint hne) (P.left_root_region i k) h

private theorem right_root_in_own_region {i : Fin m} {j k : Fin t}
    (h : P.portal i.succ k ∈ P.ringRegion i j) : k = j := by
  by_contra hne
  exact Set.disjoint_left.mp (P.ringRegion_disjoint hne) (P.right_root_region i k) h

/-- All vertices belonging to the nominated cycle bag of one rail, in
any layer of the original portion. -/
def cylinderRail (j : Fin t) : Set V :=
  ⋃ i, Subtype.val '' (P.cycle i).bag j

theorem cylinderRail_disjoint {j k : Fin t} (hne : j ≠ k) :
    Disjoint (P.cylinderRail j) (P.cylinderRail k) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hy
  have combine {i l : Fin m} {j k : Fin t} (h : i.val < l.val)
      (hi : x ∈ P.ringRegion i j) (hl : x ∈ P.ringRegion l k) : j = k := by
    obtain ⟨he, hx⟩ := P.layer_overlap_of_lt h (P.region_mem_layer hi) (P.region_mem_layer hl)
    obtain ⟨z, rfl⟩ := hx
    have hi := P.right_root_in_own_region hi
    have hL : P.portal l.castSucc z ∈ P.ringRegion l k := by rw [← he]; exact hl
    exact hi.symm.trans (P.root_in_own_region hL)
  rcases lt_trichotomy i.val l.val with h | h | h
  · exact hne (combine h hi hl)
  · have he : i = l := Fin.ext h
    subst l
    exact Set.disjoint_left.mp (P.ringRegion_disjoint hne) hi hl
  · exact hne (combine h hl hi).symm

theorem portal_mem_cylinderRail (i : Fin (m + 1)) (j : Fin t) :
    P.portal i j ∈ P.cylinderRail j := by
  apply Fin.lastCases (motive := fun i => P.portal i j ∈ P.cylinderRail j) _ _ i
  · let i : Fin m := ⟨m - 1, by have := P.length_pos; omega⟩
    have he : i.succ = Fin.last m := Fin.ext (by
      have := P.length_pos
      change m - 1 + 1 = m
      omega)
    rw [← he]
    exact Set.mem_iUnion.mpr ⟨i, P.right_root_region i j⟩
  · intro i
    exact Set.mem_iUnion.mpr ⟨i, P.left_root_region i j⟩

theorem walk_along_cylinderRail (i : Fin m) (j : Fin t) :
    ∃ p : G.Walk (P.portal i.castSucc j) (P.portal i.succ j),
      walkVertices p ⊆ (P.layer i).verts ∩ P.cylinderRail j := by
  obtain ⟨p, -, hp⟩ := P.raw_ring_path i j
  exact ⟨p, fun _ hx => ⟨P.region_mem_layer (hp hx), Set.mem_iUnion.mpr ⟨i, hp hx⟩⟩⟩

/-- A cut of size at most one misses the full nominated bags of some
rail, including all of its portal vertices. -/
theorem exists_cylinderRail_avoiding [Finite V] (Z : Set V) (hZ : Z.ncard ≤ 1) :
    ∃ j, Disjoint (P.cylinderRail j) Z := by
  classical
  have ht := P.circumference
  let i : Fin t := ⟨0, by omega⟩
  let j : Fin t := ⟨1, by omega⟩
  by_contra! h
  obtain ⟨x, hx, hxZ⟩ := Set.not_disjoint_iff.mp (h i)
  obtain ⟨y, hy, hyZ⟩ := Set.not_disjoint_iff.mp (h j)
  have hne : i ≠ j := by
    intro h
    have he := congrArg Fin.val h
    change 0 = 1 at he
    contradiction
  have hxy : x ≠ y := fun he => Set.disjoint_left.mp (P.cylinderRail_disjoint hne) hx (he.symm ▸ hy)
  have hsub : ({x, y} : Set V) ⊆ Z := Set.insert_subset hxZ (Set.singleton_subset_iff.mpr hyZ)
  exact (by omega : ¬ 2 ≤ Z.ncard) ((Set.ncard_pair hxy).symm.trans_le (Set.ncard_le_ncard hsub))

end CylindricalPortion

namespace CylindricalPortion

variable (P : CylindricalPortion G S (2 * r + 1) t)

private def ringLayer (i : Fin (r + 1)) : Fin (2 * r + 1) := ⟨2 * i.val, by have := i.isLt; omega⟩

private def gapLayer (i : Fin (r + 1)) (h : i.val < r) : Fin (2 * r + 1) :=
  ⟨2 * i.val + 1, by omega⟩

private def gridRegion (j : CylinderCoordinate (r + 1) t) : Set V :=
  P.ringRegion (ringLayer (ofLex j).1) (ofLex j).2

private theorem gridRegion_disjoint {i j : CylinderCoordinate (r + 1) t} (h : i ≠ j) :
    Disjoint (P.gridRegion i) (P.gridRegion j) := by
  have separate {i j : CylinderCoordinate (r + 1) t} (hlt : (ofLex i).1 < (ofLex j).1) :
      Disjoint (P.gridRegion i) (P.gridRegion j) := by
    have he : (ringLayer (ofLex i).1).succ < (ringLayer (ofLex j).1).castSucc := by
      change 2 * (ofLex i).1.val + 1 < 2 * (ofLex j).1.val
      change (ofLex i).1.val < (ofLex j).1.val at hlt
      omega
    exact (P.separated _ _ he).mono
      (fun _ hv => P.region_mem_layer hv) (fun _ hv => P.region_mem_layer hv)
  rcases lt_trichotomy (ofLex i).1 (ofLex j).1 with hlt | he | hgt
  · exact separate hlt
  · have hne : (ofLex i).2 ≠ (ofLex j).2 := fun hs =>
      h (ofLex.injective (Prod.ext he hs))
    unfold gridRegion
    rw [he]
    exact P.ringRegion_disjoint hne
  · exact (separate hgt).symm

private theorem lateral_path {i j : CylinderCoordinate (r + 1) t}
    (hlevel : (ofLex i).1 = (ofLex j).1)
    (h : (railCycle t).Adj (ofLex i).2 (ofLex j).2) :
    ∃ p : ConnectingPath G (P.gridRegion i) (P.gridRegion j), p.interior = ∅ := by
  let k := ringLayer (ofLex i).1
  obtain ⟨x, hx, y, hy, he⟩ := (P.cycle k).contact h
  have hAdj : G.Adj x.val y.val := (P.layer k).hom.map_adj he
  have hpic : y.val ∈ P.gridRegion j := by
    unfold gridRegion
    rw [← hlevel]
    exact ⟨y, hy, rfl⟩
  refine ⟨⟨x.val, y.val, ⟨x, hx, rfl⟩, hpic, hAdj.toWalk, ?_⟩, ?_⟩
  · simp [Adj.toWalk, Walk.isPath_def, hAdj.ne]
  · apply eq_empty_of_forall_notMem
    rintro v ⟨hv, hvx, hvy⟩
    change v ∈ hAdj.toWalk.support at hv
    simp [Adj.toWalk, hvx, hvy] at hv

private theorem longitudinal_path {i j : CylinderCoordinate (r + 1) t}
    (hs : (ofLex i).2 = (ofLex j).2)
    (h : (ofLex i).1.val + 1 = (ofLex j).1.val) :
    ∃ (p : ConnectingPath G (P.gridRegion i) (P.gridRegion j))
      (hg : (ofLex i).1.val < r),
      walkVertices p.walk ⊆ P.ringRegion (gapLayer (ofLex i).1 hg) (ofLex i).2 ∧
      ∀ k, Disjoint p.interior (P.gridRegion k) := by
  have hj := (ofLex j).1.isLt
  have hg : (ofLex i).1.val < r := by omega
  let f := gapLayer (ofLex i).1 hg
  have hf : f.val = 2 * (ofLex i).1.val + 1 := rfl
  have lf : (ringLayer (ofLex i).1).succ = f.castSucc := Fin.ext rfl
  have fr : f.succ = (ringLayer (ofLex j).1).castSucc := Fin.ext (by
    change 2 * (ofLex i).1.val + 1 + 1 = 2 * (ofLex j).1.val
    omega)
  let v := (ofLex i).2
  obtain ⟨p, hp, harea⟩ := P.raw_ring_path f v
  have hstart : P.portal f.castSucc v ∈ P.gridRegion i := by
    rw [← lf]
    exact P.right_root_region _ _
  have hend : P.portal f.succ v ∈ P.gridRegion j := by
    rw [fr]
    unfold gridRegion
    rw [← hs]
    exact P.left_root_region _ _
  refine ⟨⟨_, _, hstart, hend, p, hp⟩, hg, harea, ?_⟩
  intro k
  rw [Set.disjoint_left]
  intro x hx hk
  have hxgap : x ∈ P.ringRegion f v := harea hx.1
  have hxg := P.region_mem_layer hxgap
  have hxk := P.region_mem_layer hk
  by_cases hl : (ofLex k).1.val ≤ (ofLex i).1.val
  · have hle : (ringLayer (ofLex k).1).succ ≤ f.castSucc := by
      change 2 * (ofLex k).1.val + 1 ≤ 2 * (ofLex i).1.val + 1
      omega
    rcases lt_or_eq_of_le hle with hlt | he
    · exact Set.disjoint_left.mp (P.separated _ _ hlt) hxk hxg
    · have hxP : x ∈ range (P.portal f.castSucc) := by
        rw [← he, ← P.consecutive _ _ he]
        exact ⟨hxk, hxg⟩
      obtain ⟨q, rfl⟩ := hxP
      have eq := P.root_in_own_region hxgap
      exact hx.2.1 (congrArg (P.portal f.castSucc) eq)
  · have hle : f.succ ≤ (ringLayer (ofLex k).1).castSucc := by
      change 2 * (ofLex i).1.val + 1 + 1 ≤ 2 * (ofLex k).1.val
      omega
    rcases lt_or_eq_of_le hle with hlt | he
    · exact Set.disjoint_left.mp (P.separated _ _ hlt) hxg hxk
    · have hxP : x ∈ range (P.portal f.succ) := by
        rw [← P.consecutive _ _ he]
        exact ⟨hxg, hxk⟩
      obtain ⟨q, rfl⟩ := hxP
      have eq := P.right_root_in_own_region hxgap
      exact hx.2.2 (congrArg (P.portal f.succ) eq)

private theorem grid_route {i j : CylinderCoordinate (r + 1) t} (hij : i < j)
    (h : (ringGrid (r + 1) t).Adj i j) :
    ∃ p : ConnectingPath G (P.gridRegion i) (P.gridRegion j),
      (∀ k, Disjoint p.interior (P.gridRegion k)) ∧
      (p.interior = ∅ ∨ ∃ hg : (ofLex i).1.val < r,
        walkVertices p.walk ⊆ P.ringRegion (gapLayer (ofLex i).1 hg) (ofLex i).2) := by
  rcases h with ⟨hs, he⟩ | ⟨hs, hlevels⟩
  · obtain ⟨p, hp⟩ := P.lateral_path hs he
    exact ⟨p, fun _ => by rw [hp]; simp, Or.inl hp⟩
  · have hlevel : (ofLex i).1.val + 1 = (ofLex j).1.val := by
      refine hlevels.resolve_right ?_
      intro hr
      rcases Prod.Lex.lt_iff.mp hij with hlt | ⟨he, -⟩
      · change (ofLex i).1.val < (ofLex j).1.val at hlt
        omega
      · have hv := congrArg Fin.val he
        omega
    obtain ⟨p, hg, hp, hcl⟩ := P.longitudinal_path hs hlevel
    exact ⟨p, hcl, Or.inr ⟨hg, hp⟩⟩

private theorem distinct_gap_regions {i j : CylinderCoordinate (r + 1) t} (hne : i ≠ j)
    {hi : (ofLex i).1.val < r} {hj : (ofLex j).1.val < r} :
    Disjoint (P.ringRegion (gapLayer (ofLex i).1 hi) (ofLex i).2)
      (P.ringRegion (gapLayer (ofLex j).1 hj) (ofLex j).2) := by
  have separated {i j : CylinderCoordinate (r + 1) t} {hi : (ofLex i).1.val < r}
      {hj : (ofLex j).1.val < r} (hlt : (ofLex i).1 < (ofLex j).1) :
      Disjoint (P.ringRegion (gapLayer (ofLex i).1 hi) (ofLex i).2)
        (P.ringRegion (gapLayer (ofLex j).1 hj) (ofLex j).2) := by
    have he : (gapLayer (ofLex i).1 hi).succ < (gapLayer (ofLex j).1 hj).castSucc := by
      change 2 * (ofLex i).1.val + 1 + 1 < 2 * (ofLex j).1.val + 1
      change (ofLex i).1.val < (ofLex j).1.val at hlt
      omega
    exact (P.separated _ _ he).mono (fun _ hv => P.region_mem_layer hv) (fun _ hv => P.region_mem_layer hv)
  rcases lt_trichotomy (ofLex i).1 (ofLex j).1 with hlt | he | hgt
  · exact separated hlt
  · have hr : (ofLex i).2 ≠ (ofLex j).2 := fun hs => hne (ofLex.injective (Prod.ext he hs))
    have hg : gapLayer (ofLex i).1 hi = gapLayer (ofLex j).1 hj := Fin.ext (by
      change 2 * (ofLex i).1.val + 1 = 2 * (ofLex j).1.val + 1
      rw [he])
    rw [hg]
    exact P.ringRegion_disjoint hr
  · exact (separated hgt).symm

open Classical in
private noncomputable def gridRouting : RoutedModel (ringGrid (r + 1) t) G where
  region := P.gridRegion
  connected i := P.ringRegion_connected _ _
  disjoint := fun _ _ h => P.gridRegion_disjoint h
  path := by
    intro i j hlt he
    exact (P.grid_route hlt he).choose
  clean := by
    intro i j hlt he
    exact (P.grid_route hlt he).choose_spec.1
  independent := by
    intro i j k l hij hkl he hf hne
    rcases (P.grid_route hij he).choose_spec.2 with h | ⟨hi, hi'⟩
    · rw [h]; simp
    rcases (P.grid_route hkl hf).choose_spec.2 with h | ⟨hk, hk'⟩
    · rw [h]; simp
    exact (P.distinct_gap_regions hne (hi := hi) (hj := hk)).mono
      (fun _ hx => hi' hx.1) (fun _ hx => hk' hx.1)

private theorem gridRouting_bag_le (i : CylinderCoordinate (r + 1) t) :
    P.gridRouting.toMinorModel.bag i ⊆ P.core.verts := by
  rintro x (hx | ⟨j, hij, he, hx⟩)
  · exact P.vertex_of_layer _ (P.region_mem_layer hx)
  · rcases (P.grid_route hij he).choose_spec.2 with h | ⟨k, h⟩
    · have hnil := h ▸ hx
      exact hnil.elim
    · exact P.vertex_of_layer _ (P.region_mem_layer (h hx.1))

/-- The odd layers provide the rings and the even layers supply disjoint
longitudinal paths. The end rings contain the nominated portal vertices,
and every branch set stays within the original cylinder. -/
theorem rooted_ring_grid :
    ∃ M : MinorModel (ringGrid (r + 1) t) G,
      (∀ j, P.portal 0 j ∈ M.bag (toLex (0, j))) ∧
      (∀ j, P.portal (Fin.last (2 * r + 1)) j ∈ M.bag (toLex (Fin.last r, j))) ∧
      ∀ i, M.bag i ⊆ P.core.verts := by
  let R := P.gridRouting
  refine ⟨R.toMinorModel, ?_, ?_, ?_⟩
  · intro j
    apply Or.inl
    exact P.left_root_region (ringLayer 0) j
  · intro j
    apply Or.inl
    exact P.right_root_region (ringLayer (Fin.last r)) j
  · exact P.gridRouting_bag_le

/-- If the cyclic bags partition every layer, the ring-grid construction
retains every designated vertex of each ring layer in its nominated ring. -/
theorem rooted_ring_grid_covers_rings
    (cover : ∀ i, (⋃ j, (P.cycle i).bag j) = univ) :
    ∃ M : MinorModel (ringGrid (r + 1) t) G,
      (∀ i, M.bag i ⊆ P.core.verts) ∧
      ∀ (i : Fin (r + 1)) (x : V), x ∈ (P.layer ⟨2 * i.val, by have := i.isLt; omega⟩).verts →
        ∃ j, x ∈ M.bag (toLex (i, j)) := by
  let R := P.gridRouting
  refine ⟨R.toMinorModel, P.gridRouting_bag_le, ?_⟩
  intro i x hx
  have he : (⟨x, hx⟩ : (P.layer (ringLayer i)).verts) ∈ ⋃ j, (P.cycle (ringLayer i)).bag j := by
    rw [cover]
    exact mem_univ _
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp he
  exact ⟨j, Or.inl ⟨⟨x, hx⟩, hj, rfl⟩⟩

/-- The contact-preserving ring grid also keeps the nominated vertices
of both outermost portals in their specified bags. -/
theorem rooted_ring_grid_with_ends
    (cover : ∀ i, (⋃ j, (P.cycle i).bag j) = univ) :
    ∃ M : MinorModel (ringGrid (r + 1) t) G,
      (∀ j, P.portal 0 j ∈ M.bag (toLex (0, j))) ∧
      (∀ j, P.portal (Fin.last (2 * r + 1)) j ∈ M.bag (toLex (Fin.last r, j))) ∧
      (∀ i, M.bag i ⊆ P.core.verts) ∧
      ∀ (i : Fin (r + 1)) (x : V), x ∈ (P.layer ⟨2 * i.val, by have := i.isLt; omega⟩).verts →
        ∃ j, x ∈ M.bag (toLex (i, j)) := by
  let R := P.gridRouting
  refine ⟨R.toMinorModel, ?_, ?_, P.gridRouting_bag_le, ?_⟩
  · intro j
    exact Or.inl (P.left_root_region (ringLayer 0) j)
  · intro j
    exact Or.inl (P.right_root_region (ringLayer (Fin.last r)) j)
  · intro i x hx
    have he : (⟨x, hx⟩ : (P.layer (ringLayer i)).verts) ∈ ⋃ j, (P.cycle (ringLayer i)).bag j := by
      rw [cover]
      exact mem_univ _
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp he
    exact ⟨j, Or.inl ⟨⟨x, hx⟩, hj, rfl⟩⟩

/-- Two disjoint return paths, with endpoints distinct on each portal
and with their interiors disjoint from the cylinder. -/
structure ExteriorReturns (P : CylindricalPortion G S (2 * r + 1) t) where
  left : Fin 2 ↪ Fin t
  right : Fin 2 ↪ Fin t
  path : ∀ k, G.Walk (P.portal 0 (left k)) (P.portal (Fin.last (2 * r + 1)) (right k))
  isPath : ∀ k, (path k).IsPath
  outside : ∀ k, ∀ x ∈ (path k).support,
    x ≠ P.portal 0 (left k) → x ≠ P.portal (Fin.last (2 * r + 1)) (right k) →
      x ∈ P.exterior.verts \ P.boundary
  disjoint_supports : Disjoint (walkVertices (path 0)) (walkVertices (path 1))

namespace ExteriorReturns

variable {P} (B : ExteriorReturns P)

private theorem connect_link (hr : 0 < r)
    {i j : CylinderCoordinate (r + 1) t} (hi : i < j)
    (he : (linkedRingGrid r B.left B.right).Adj i j) :
    ∃ p : ConnectingPath G (P.gridRegion i) (P.gridRegion j),
      (∀ k, Disjoint p.interior (P.gridRegion k)) ∧
      (p.interior = ∅ ∨
        (∃ hg : (ofLex i).1.val < r,
          walkVertices p.walk ⊆ P.ringRegion (gapLayer (ofLex i).1 hg) (ofLex i).2) ∨
        ∃ k, i = toLex (0, B.left k) ∧ p.interior ⊆ walkVertices (B.path k) ∧
          Disjoint p.interior P.core.verts) := by
  rcases he with he | ⟨hne, k, he⟩
  · obtain ⟨p, hc, hp⟩ := P.grid_route hi he
    exact ⟨p, hc, hp.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
  · have hv : ∃ k : Fin 2, i = toLex (0, B.left k) ∧ j = toLex (Fin.last r, B.right k) := by
      refine ⟨k, he.resolve_right ?_⟩
      rintro ⟨rfl, rfl⟩
      rcases Prod.Lex.toLex_lt_toLex.mp hi with ht | ⟨ht, -⟩
      · exact Fin.not_lt_zero _ ht
      · have hv := congrArg Fin.val ht
        change r = 0 at hv
        omega
    obtain ⟨k, rfl, rfl⟩ := hv
    let p : ConnectingPath G (P.gridRegion (toLex (0, B.left k)))
        (P.gridRegion (toLex (Fin.last r, B.right k))) :=
      ⟨_, _, P.left_root_region (ringLayer 0) _, P.right_root_region (ringLayer (Fin.last r)) _,
        B.path k, B.isPath k⟩
    have hd : Disjoint p.interior P.core.verts := by
      rw [Set.disjoint_left]
      intro x hx hc
      have hz := B.outside k x hx.1 hx.2.1 hx.2.2
      have e := P.exterior_portals
      change P.core.verts ∩ P.exterior.verts = P.boundary at e
      apply hz.2
      rw [← e]
      exact ⟨hc, hz.1⟩
    exact ⟨p, fun _ => hd.mono Set.Subset.rfl (fun _ hx => P.vertex_of_layer _ (P.region_mem_layer hx)),
      Or.inr (Or.inr ⟨k, rfl, fun _ hx => hx.1, hd⟩)⟩

private theorem return_supports_disjoint {i j : Fin 2} (h : i ≠ j) :
    Disjoint (walkVertices (B.path i)) (walkVertices (B.path j)) := by
  have choices : ∀ p q : Fin 2, p ≠ q → (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by decide
  rcases choices i j h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact B.disjoint_supports
  · exact B.disjoint_supports.symm

open Classical in
private noncomputable def linkedRouting (hr : 0 < r) :
    RoutedModel (linkedRingGrid r B.left B.right) G where
  region := P.gridRegion
  connected i := P.ringRegion_connected _ _
  disjoint := fun _ _ h => P.gridRegion_disjoint h
  path := by
    intro i j hlt he
    exact (B.connect_link hr hlt he).choose
  clean := by
    intro i j hlt he
    exact (B.connect_link hr hlt he).choose_spec.1
  independent := by
    intro i j k l hij hkl he hf hne
    rcases (B.connect_link hr hij he).choose_spec.2 with hi | ⟨hi, hi'⟩ | ⟨p, hp, hpi, hpc⟩
    · rw [hi]; simp
    · rcases (B.connect_link hr hkl hf).choose_spec.2 with hk | ⟨hk, hk'⟩ | ⟨q, hq, hqi, hqc⟩
      · rw [hk]; simp
      · exact (P.distinct_gap_regions hne (hi := hi) (hj := hk)).mono
          (fun _ hx => hi' hx.1) (fun _ hx => hk' hx.1)
      · exact hqc.symm.mono (fun _ hx => P.vertex_of_layer _ (P.region_mem_layer (hi' hx.1)))
          Set.Subset.rfl
    · rcases (B.connect_link hr hkl hf).choose_spec.2 with hk | ⟨hk, hk'⟩ | ⟨q, hq, hqi, hqc⟩
      · rw [hk]; simp
      · exact hpc.mono Set.Subset.rfl (fun _ hx => P.vertex_of_layer _ (P.region_mem_layer (hk' hx.1)))
      · have hpq : p ≠ q := fun eq =>
          hne (hp.trans ((congrArg (fun s => toLex (0, B.left s)) eq).trans hq.symm))
        exact (B.return_supports_disjoint hpq).mono hpi hqi

/-- The return paths realise precisely the two extra edges of the linked
cylinder. Every bag still contains a core vertex, and no bag uses S. -/
theorem linked_grid (hr : 0 < r) :
    ∃ M : MinorModel (linkedRingGrid r B.left B.right) G,
      ∀ i, (M.bag i ∩ P.core.verts).Nonempty ∧ Disjoint (M.bag i) S := by
  let R := B.linkedRouting hr
  refine ⟨R.toMinorModel, ?_⟩
  intro i
  constructor
  · let x := P.portal (ringLayer (ofLex i).1).castSucc (ofLex i).2
    have hx := P.left_root_region (ringLayer (ofLex i).1) (ofLex i).2
    exact ⟨x, Or.inl hx, P.vertex_of_layer _ (P.region_mem_layer hx)⟩
  · rw [Set.disjoint_left]
    intro x hx hs
    rcases hx with hx | ⟨j, hij, he, hx⟩
    · exact Set.disjoint_left.mp P.core_disjoint_deleted (P.vertex_of_layer _ (P.region_mem_layer hx)) hs
    · rcases (B.connect_link hr hij he).choose_spec.2 with hi | ⟨hi, hi'⟩ | ⟨p, hp, hpi, hpc⟩
      · have hnil := hi ▸ hx
        exact hnil.elim
      · exact Set.disjoint_left.mp P.core_disjoint_deleted
          (P.vertex_of_layer _ (P.region_mem_layer (hi' hx.1))) hs
      · have hp' := hpi hx
        have hxs : x ≠ P.portal 0 (B.left p) := fun h => by
          apply Set.disjoint_left.mp hpc hx
          rw [h]
          exact P.portal_subset_core _ ⟨B.left p, rfl⟩
        have hxe : x ≠ P.portal (Fin.last (2 * r + 1)) (B.right p) := fun h => by
          apply Set.disjoint_left.mp hpc hx
          rw [h]
          exact P.portal_subset_core _ ⟨B.right p, rfl⟩
        have hex := (B.outside p x hp' hxs hxe).1
        have le : P.exterior ≤ (⊤ : G.Subgraph).induce Sᶜ :=
          P.union_deleted ▸ (le_sup_right : P.exterior ≤ P.core ⊔ P.exterior)
        exact (le.1 hex : x ∉ S) hs

end ExteriorReturns

end CylindricalPortion
end Paper2
