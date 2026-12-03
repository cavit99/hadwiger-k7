module

public import Paper2.Surfaces.KleinSquareMesh
import Mathlib.Analysis.Convex.GaugeRescale

/-! The complementary regions of the Klein mesh are the open halves of
its rectangular grid cells. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface Set Topology

theorem openDisc_connected {X : Type} [TopologicalSpace X] {A : Set X}
    (hA : IsOpenDisc A) : IsConnected A := by
  obtain ⟨_,⟨h⟩⟩ := hA
  let : ConnectedSpace OpenUnitDisc := isConnected_iff_connectedSpace.mp
    ((convex_ball _ _).isConnected ⟨0, by simp⟩)
  let f : OpenUnitDisc → X := Subtype.val ∘ h
  have hf : Continuous f := continuous_subtype_val.comp h.continuous
  have hr : f '' univ = A := by
    rw [image_univ, show f = Subtype.val ∘ h from rfl, Set.range_comp]
    simp [h.surjective.range_eq]
  rw [← hr]
  exact isConnected_univ.image f hf.continuousOn

/-- A disjoint partition of the complement into open discs enumerates the
regions of the drawing. -/
theorem regions_of_open_discs {X I : Type} [TopologicalSpace X]
    (D : Drawing X) (face : I → Set X) (hU : D.Uᶜ = ⋃ c, face c)
    (hdisc : ∀ c, IsOpenDisc (face c)) (hdis : Pairwise fun c d => Disjoint (face c) (face d)) :
    D.R = range face := by
  change componentsIn (univ \ D.U) = _
  rw [← compl_eq_univ_sdiff]
  have hs (c : I) : face c ⊆ D.Uᶜ := by rw [hU]; exact subset_iUnion _ c
  have hpart (c : I) (x : X) (hx : x ∈ face c) : connectedComponentIn D.Uᶜ x = face c := by
    refine subset_antisymm ?_
      ((openDisc_connected (hdisc c)).isPreconnected.subset_connectedComponentIn hx (hs c))
    let rest := ⋃ d : {d : I // d ≠ c}, face d.val
    have hopen : IsOpen rest := isOpen_iUnion fun d => (hdisc d.val).1
    have hd : Disjoint (face c) rest := by
      refine Set.disjoint_left.mpr ?_
      rintro z hzc hzr
      obtain ⟨d,hzd⟩ := mem_iUnion.mp hzr
      exact Set.disjoint_left.mp (hdis d.property.symm) hzc hzd
    have hu : D.Uᶜ ⊆ face c ∪ rest := by
      rw [hU]
      intro z hz
      obtain ⟨d,hd⟩ := mem_iUnion.mp hz
      by_cases he : d = c
      · exact Or.inl (he ▸ hd)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨d,he⟩,hd⟩)
    exact (isPreconnected_connectedComponentIn.subset_or_subset (hdisc c).1 hopen hd
      ((connectedComponentIn_subset _ _).trans hu)).resolve_right
      (fun h => Set.disjoint_left.mp hd hx (h (mem_connectedComponentIn (hs c hx))))
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨c,hc⟩ := mem_iUnion.mp (hU ▸ hx)
    exact ⟨c,(hpart c x hc).symm⟩
  · rintro ⟨c,rfl⟩
    obtain ⟨x,hx⟩ := (openDisc_connected (hdisc c)).nonempty
    exact ⟨x,hs c hx,hpart c x hx⟩

end Paper2.Surfaces

namespace Paper2.Surfaces.KleinSquareMesh

open GraphMinor Surface Set Topology SimpleGraph

noncomputable section

private def planePoint (x y : ℝ) : EuclideanPlane := WithLp.toLp 2 ![x, y]

def squarePlane (p : Square) : EuclideanPlane := WithLp.toLp 2 ![p.1.val, p.2.val]

theorem squarePlane_continuous : Continuous squarePlane := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_subtype_val.comp continuous_fst
  · exact continuous_subtype_val.comp continuous_snd

theorem squarePlane_injective : Function.Injective squarePlane := by
  intro p q h
  exact Prod.ext (Subtype.ext (congrArg (fun z : EuclideanPlane => z 0) h))
    (Subtype.ext (congrArg (fun z : EuclideanPlane => z 1) h))

theorem squarePlane_range (z : EuclideanPlane) :
    z ∈ range squarePlane ↔ (z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ Icc (0 : ℝ) 1) := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1.property, p.2.property⟩
  · rintro ⟨hx, hy⟩
    refine ⟨(⟨z 0, hx⟩, ⟨z 1, hy⟩), ?_⟩
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    funext i
    fin_cases i <;> rfl

def normX (j : ℕ) : EuclideanPlane →L[ℝ] ℝ :=
  (j : ℝ) • ((ContinuousLinearMap.proj 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)

def normY (j : ℕ) : EuclideanPlane →L[ℝ] ℝ :=
  (↑(2 * j : ℕ) : ℝ) •
    ((ContinuousLinearMap.proj 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)

private theorem normX_apply (j : ℕ) (z : EuclideanPlane) : normX j z = z 0 * j := by
  change (j : ℝ) * z 0 = z 0 * j
  exact mul_comm ..

private theorem normY_apply (j : ℕ) (z : EuclideanPlane) : normY j z = z 1 * ↑(2 * j : ℕ) := by
  change (↑(2 * j : ℕ) : ℝ) * z 1 = z 1 * ↑(2 * j : ℕ)
  exact mul_comm ..

/-- A choice of half of a rectangular cell determines one triangle. -/
abbrev Cell (j : ℕ) := Vertex j × Bool

variable {j : ℕ}

def diagonalFunctional (c : Cell j) : EuclideanPlane →L[ℝ] ℝ :=
  if c.1.2.val % 2 = 0 then normX j + normY j else normY j - normX j

def diagonalOffset (c : Cell j) : ℝ :=
  if c.1.2.val % 2 = 0 then (c.1.1.val : ℝ) + c.1.2.val + 1
  else (c.1.2.val : ℝ) - c.1.1.val

def halfPlane (c : Cell j) : Set EuclideanPlane :=
  (diagonalFunctional c) ⁻¹' (if c.2 then Ioi (diagonalOffset c) else Iio (diagonalOffset c))

def planeFace (c : Cell j) : Set EuclideanPlane :=
  ((normX j) ⁻¹' Ioo (c.1.1.val : ℝ) (c.1.1.val + 1) ∩
    (normY j) ⁻¹' Ioo (c.1.2.val : ℝ) (c.1.2.val + 1)) ∩ halfPlane c

private theorem planeFace_spec (c : Cell j) (z : EuclideanPlane) :
    z ∈ planeFace c ↔
      (c.1.1.val : ℝ) < normX j z ∧ normX j z < (c.1.1.val : ℝ) + 1 ∧
      (c.1.2.val : ℝ) < normY j z ∧ normY j z < (c.1.2.val : ℝ) + 1 ∧
      (if c.2 then 0 < diagonalLevel c.1.1.val c.1.2.val (normX j z) (normY j z)
        else diagonalLevel c.1.1.val c.1.2.val (normX j z) (normY j z) < 0) := by
  have h : diagonalFunctional c z - diagonalOffset c =
      diagonalLevel c.1.1.val c.1.2.val (normX j z) (normY j z) := by
    by_cases he : c.1.2.val % 2 = 0 <;>
      simp [diagonalFunctional, diagonalOffset, diagonalLevel, he] <;> ring
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩, hd⟩
    refine ⟨hx₀, hx₁, hy₀, hy₁, ?_⟩
    cases hs : c.2
    · have hd' : diagonalFunctional c z < diagonalOffset c := by simpa [halfPlane, hs] using hd
      simpa [hs, ← h] using sub_neg.mpr hd'
    · have hd' : diagonalOffset c < diagonalFunctional c z := by simpa [halfPlane, hs] using hd
      simpa [hs, ← h] using sub_pos.mpr hd'
  · rintro ⟨hx₀, hx₁, hy₀, hy₁, hd⟩
    refine ⟨⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩, ?_⟩
    cases hs : c.2
    · have hd' : diagonalFunctional c z - diagonalOffset c < 0 := by simpa [hs, ← h] using hd
      simpa [halfPlane, hs] using sub_neg.mp hd'
    · have hd' : 0 < diagonalFunctional c z - diagonalOffset c := by simpa [hs, ← h] using hd
      simpa [halfPlane, hs] using sub_pos.mp hd'

private theorem planeFace_open (c : Cell j) : IsOpen (planeFace c) := by
  refine ((isOpen_Ioo.preimage (normX j).continuous).inter
    (isOpen_Ioo.preimage (normY j).continuous)).inter ?_
  unfold halfPlane
  apply IsOpen.preimage (diagonalFunctional c).continuous
  split
  · exact isOpen_Ioi
  · exact isOpen_Iio

private theorem planeFace_convex (c : Cell j) : Convex ℝ (planeFace c) := by
  refine (((convex_Ioo ..).linear_preimage (normX j).toLinearMap).inter
    ((convex_Ioo ..).linear_preimage (normY j).toLinearMap)).inter ?_
  change Convex ℝ ((diagonalFunctional c).toLinearMap ⁻¹' _)
  apply Convex.linear_preimage
  split
  · exact convex_Ioi _
  · exact convex_Iio _

private theorem planeFace_strict (c : Cell j) {z : EuclideanPlane} (hz : z ∈ planeFace c) :
    z 0 ∈ Ioo (0 : ℝ) 1 ∧ z 1 ∈ Ioo (0 : ℝ) 1 := by
  have hj : 0 < j := Nat.zero_lt_of_lt c.1.1.isLt
  obtain ⟨hx, hx', hy, hy', _⟩ := (planeFace_spec c z).mp hz
  rw [normX_apply] at hx hx'
  rw [normY_apply] at hy hy'
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hm' : (0 : ℝ) < ↑(2 * j : ℕ) := by positivity
  have hc : (c.1.1.val : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt c.1.1.isLt
  have hr : (c.1.2.val : ℝ) + 1 ≤ ↑(2 * j : ℕ) := by exact_mod_cast Nat.succ_le_of_lt c.1.2.isLt
  exact ⟨⟨pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt hx) hj'.le,
    lt_of_mul_lt_mul_right (by simpa using hx'.trans_le hc) hj'.le⟩,
    ⟨pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt hy) hm'.le,
    lt_of_mul_lt_mul_right (by simpa using hy'.trans_le hr) hm'.le⟩⟩

private theorem planeFace_range (c : Cell j) : planeFace c ⊆ range squarePlane := by
  intro z hz
  obtain ⟨hx, hy⟩ := planeFace_strict c hz
  exact (squarePlane_range z).mpr ⟨⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2.le⟩⟩

private theorem planeFace_nonempty (c : Cell j) : (planeFace c).Nonempty := by
  have hj : 0 < j := Nat.zero_lt_of_lt c.1.1.isLt
  have hj' : (j : ℝ) ≠ 0 := by positivity
  have hm' : (↑(2 * j : ℕ) : ℝ) ≠ 0 := by positivity
  have test (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
      (hd : if c.2 then 0 < diagonalLevel c.1.1.val c.1.2.val (c.1.1.val + a) (c.1.2.val + b)
        else diagonalLevel c.1.1.val c.1.2.val (c.1.1.val + a) (c.1.2.val + b) < 0) :
      (planeFace c).Nonempty := by
    let z := planePoint ((c.1.1.val + a) / j) ((c.1.2.val + b) / ↑(2 * j : ℕ))
    refine ⟨z, (planeFace_spec c z).mpr ?_⟩
    have hx : normX j z = c.1.1.val + a := (normX_apply j z).trans (div_mul_cancel₀ _ hj')
    have hy : normY j z = c.1.2.val + b := (normY_apply j z).trans (div_mul_cancel₀ _ hm')
    rw [hx, hy]
    exact ⟨by linarith, by linarith, by linarith, by linarith, hd⟩
  by_cases he : c.1.2.val % 2 = 0 <;> cases hs : c.2
  · apply test (1 / 4) (1 / 4) <;> norm_num [diagonalLevel, he, hs]
    linarith
  · apply test (3 / 4) (3 / 4) <;> norm_num [diagonalLevel, he, hs]
    linarith
  · apply test (3 / 4) (1 / 4) <;> norm_num [diagonalLevel, he, hs]
    linarith
  · apply test (1 / 4) (3 / 4) <;> norm_num [diagonalLevel, he, hs]
    linarith

private theorem planeFace_openDisc (c : Cell j) : IsOpenDisc (planeFace c) := by
  have hb := (isCompact_range squarePlane_continuous).isBounded.subset (planeFace_range c)
  have hn : (interior (planeFace c)).Nonempty := by
    rw [(planeFace_open c).interior_eq]
    exact planeFace_nonempty c
  obtain ⟨e, he, _, _⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (planeFace_convex c) hn hb
  rw [(planeFace_open c).interior_eq] at he
  exact ⟨planeFace_open c, ⟨((e.image _).trans (Homeomorph.setCongr he)).symm⟩⟩

/-- The open triangle in the square before the quotient. -/
def squareFace (c : Cell j) : Set Square := squarePlane ⁻¹' planeFace c

/-- The image of the open triangle in the Klein bottle. -/
def face (c : Cell j) : Set SurfaceKind.klein.Space := kleinPoint '' squareFace c

private theorem squareFace_strict (c : Cell j) : ∀ p ∈ squareFace c, ¬ OnSide p.1 ∧ ¬ OnSide p.2 := by
  intro p hp
  obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩ := planeFace_strict c hp
  exact ⟨fun h => h.elim (fun he => hx.ne' (congrArg Subtype.val he))
    (fun he => hx'.ne (congrArg Subtype.val he)),
    fun h => h.elim (fun he => hy.ne' (congrArg Subtype.val he))
      (fun he => hy'.ne (congrArg Subtype.val he))⟩

theorem face_isOpenDisc (c : Cell j) : IsOpenDisc (face c) := by
  have hop : IsOpen (squareFace c) := (planeFace_open c).preimage squarePlane_continuous
  let home : squareFace c ≃ₜ planeFace c :=
    (squarePlane_continuous.isClosedEmbedding squarePlane_injective).isEmbedding.homeomorphOfSubsetRange
      (planeFace_range c)
  obtain ⟨_, ⟨p⟩⟩ := planeFace_openDisc c
  exact ⟨isOpen_kleinPoint_image_interior (squareFace_strict c) hop,
    ⟨(p.trans home.symm).trans (kleinPoint_interiorChart (squareFace_strict c) hop)⟩⟩

private theorem squareFace_spec (c : Cell j) (p : Square) :
    p ∈ squareFace c ↔
      (c.1.1.val : ℝ) < gridX j p ∧ gridX j p < (c.1.1.val : ℝ) + 1 ∧
      (c.1.2.val : ℝ) < gridY j p ∧ gridY j p < (c.1.2.val : ℝ) + 1 ∧
      (if c.2 then 0 < diagonalLevel c.1.1.val c.1.2.val (gridX j p) (gridY j p)
        else diagonalLevel c.1.1.val c.1.2.val (gridX j p) (gridY j p) < 0) := by
  have hx : normX j (squarePlane p) = gridX j p := normX_apply j _
  have hy : normY j (squarePlane p) = gridY j p := normY_apply j _
  simpa only [squareFace, mem_preimage, hx, hy] using planeFace_spec c (squarePlane p)

private theorem squareFace_floors (c : Cell j) {p : Square} (hp : p ∈ squareFace c) :
    ⌊gridX j p⌋₊ = c.1.1.val ∧ ⌊gridY j p⌋₊ = c.1.2.val := by
  obtain ⟨hx, hx', hy, hy', _⟩ := (squareFace_spec c p).mp hp
  exact ⟨(Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hx.le)).mpr ⟨hx.le, hx'⟩,
    (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hy.le)).mpr ⟨hy.le, hy'⟩⟩

private theorem squareFace_away_trace (c : Cell j) {p : Square} (hp : p ∈ squareFace c) :
    ¬ gridTrace j p := by
  obtain ⟨hcx, hcy⟩ := squareFace_floors c hp
  obtain ⟨hx, _, hy, _, hd⟩ := (squareFace_spec c p).mp hp
  unfold gridTrace
  rw [hcx, hcy]
  rintro (he | he | he)
  · exact hx.ne' he
  · exact hy.ne' he
  · rw [he] at hd
    cases hs : c.2 <;> simp [hs] at hd

private theorem squareFace_exists {p : Square} (hp : p.1 ≠ 1 ∧ p.2 ≠ 1)
    (hj : 0 < j) (h : ¬ gridTrace j p) : ∃ c : Cell j, p ∈ squareFace c := by
  let x := gridX j p
  let y := gridY j p
  have hx0 : 0 ≤ x := mul_nonneg p.1.property.1 (by positivity)
  have hy0 : 0 ≤ y := mul_nonneg p.2.property.1 (by positivity)
  have hxlt : x < j := by
    have hlt : p.1.val < 1 := p.1.property.2.lt_of_ne (fun h => hp.1 (Subtype.ext h))
    calc
      x = p.1.val * (j : ℝ) := rfl
      _ < 1 * (j : ℝ) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = j := one_mul _
  have hylt : y < ↑(2 * j : ℕ) := by
    have hlt : p.2.val < 1 := p.2.property.2.lt_of_ne (fun h => hp.2 (Subtype.ext h))
    calc
      y = p.2.val * (↑(2 * j : ℕ) : ℝ) := rfl
      _ < 1 * (↑(2 * j : ℕ) : ℝ) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = ↑(2 * j : ℕ) := one_mul _
  let c : Fin j := ⟨⌊x⌋₊, (Nat.floor_lt hx0).mpr hxlt⟩
  let r : Fin (2 * j) := ⟨⌊y⌋₊, (Nat.floor_lt hy0).mpr hylt⟩
  have hx : (c.val : ℝ) < x := (Nat.floor_le hx0).lt_of_ne (fun he => h (Or.inl he.symm))
  have hy : (r.val : ℝ) < y := (Nat.floor_le hy0).lt_of_ne (fun he => h (Or.inr (Or.inl he.symm)))
  have hd : diagonalLevel c.val r.val x y ≠ 0 := fun he => h (Or.inr (Or.inr he))
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · exact ⟨((c, r), false), (squareFace_spec _ p).mpr
      ⟨hx, Nat.lt_floor_add_one _, hy, Nat.lt_floor_add_one _, hlt⟩⟩
  · exact ⟨((c, r), true), (squareFace_spec _ p).mpr
      ⟨hx, Nat.lt_floor_add_one _, hy, Nat.lt_floor_add_one _, hgt⟩⟩

theorem faces_disjoint : Pairwise (fun c d : Cell j => Disjoint (face c) (face d)) := by
  intro c d hne
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
  have hi := squareFace_strict d q hq
  have hpq := kleinPoint_eq_of_interior hi.1 hi.2 he
  subst q
  obtain ⟨hc, hr⟩ := squareFace_floors c hp
  obtain ⟨hc', hr'⟩ := squareFace_floors d hq
  have hcd : c.1 = d.1 := Prod.ext (Fin.ext (hc.symm.trans hc')) (Fin.ext (hr.symm.trans hr'))
  have hside : c.2 ≠ d.2 := fun h => hne (Prod.ext hcd h)
  have hcp := (squareFace_spec c p).mp hp |>.2.2.2.2
  have hdp := (squareFace_spec d p).mp hq |>.2.2.2.2
  rw [← hcd] at hdp
  cases hc₂ : c.2 <;> cases hd₂ : d.2 <;> simp [hc₂, hd₂] at hside hcp hdp <;> linarith

/-- The disjoint open triangles exhaust the complement of the drawing. -/
theorem faces_cover (hj : 4 ≤ j) : (drawing hj).drawing.Uᶜ = ⋃ c : Cell j, face c := by
  ext z
  constructor
  · intro hz
    obtain ⟨p, hx, hy, rfl⟩ := kleinPoint_exists_halfOpen z
    have hn := fun h => hz ((mem_drawing_iff_gridTrace hj ⟨hx, hy⟩).2 h)
    obtain ⟨c, hc⟩ := squareFace_exists ⟨hx, hy⟩ (by omega) hn
    exact mem_iUnion.mpr ⟨c, p, hc, rfl⟩
  · intro hz
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.mp hz
    have hside := squareFace_strict c p hp
    exact fun h => squareFace_away_trace c hp ((mem_drawing_iff_gridTrace hj
      ⟨fun h => hside.1 (Or.inr h), fun h => hside.2 (Or.inr h)⟩).1 h)

theorem drawing_regions (hj : 4 ≤ j) : (drawing hj).drawing.R = range (face (j := j)) :=
  regions_of_open_discs _ _ (faces_cover hj) face_isOpenDisc faces_disjoint

/-- The quotient drawing is cellular. -/
theorem drawing_twoCell (hj : 4 ≤ j) : (drawing hj).drawing.IsTwoCell := by
  refine ⟨?_, ?_⟩
  · exact inferInstanceAs (ConnectedSpace (Quotient (Relation.EqvGen.setoid kleinSide)))
  · intro F hF
    rw [drawing_regions hj] at hF
    obtain ⟨c, rfl⟩ := hF
    exact face_isOpenDisc c

/-- Whether to measure the horizontal triangle coordinate from the right. -/
def reversedX (c : Cell j) : Bool :=
  if c.1.2.val % 2 = 0 then c.2 else !c.2

def triangleX (c : Cell j) (p : Square) : ℝ :=
  if reversedX c then (c.1.1.val + 1 : ℝ) - gridX j p else gridX j p - c.1.1.val

def triangleY (c : Cell j) (p : Square) : ℝ :=
  if c.2 then (c.1.2.val + 1 : ℝ) - gridY j p else gridY j p - c.1.2.val

theorem squareFace_simplex (c : Cell j) (p : Square) :
    p ∈ squareFace c ↔ 0 < triangleX c p ∧ 0 < triangleY c p ∧ triangleX c p + triangleY c p < 1 := by
  rw [squareFace_spec]
  by_cases he : c.1.2.val % 2 = 0 <;> cases hs : c.2 <;>
    simp only [triangleX, triangleY, reversedX, diagonalLevel, he, hs, ite_true, ite_false,
      Bool.false_eq_true, Bool.not_true, Bool.not_false] <;>
    constructor
  all_goals
    first
    | rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    | rintro ⟨h₁, h₂, h₃⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The closed triangle, in coordinates based at its right-angle corner. -/
def closedFace (c : Cell j) : Set Square :=
    {p | 0 ≤ triangleX c p ∧ 0 ≤ triangleY c p ∧ triangleX c p + triangleY c p ≤ 1}

private theorem triangleX_continuous (c : Cell j) : Continuous (triangleX c) := by
  unfold triangleX gridX
  split <;> fun_prop

private theorem triangleY_continuous (c : Cell j) : Continuous (triangleY c) := by
  unfold triangleY gridY
  split <;> fun_prop

theorem closedFace_closed (c : Cell j) : IsClosed (closedFace c) :=
  (isClosed_le continuous_const (triangleX_continuous c)).inter
    ((isClosed_le continuous_const (triangleY_continuous c)).inter
      (isClosed_le ((triangleX_continuous c).add (triangleY_continuous c)) continuous_const))

def mixCoord (a b t : Interval) : Interval :=
  ⟨(1 - t.val) * a.val + t.val * b.val, (convex_Icc (0 : ℝ) 1) a.property b.property
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)⟩

def mixSquare (p q : Square) (t : Interval) : Square := (mixCoord p.1 q.1 t, mixCoord p.2 q.2 t)

private theorem mixSquare_continuous (p q : Square) : Continuous (mixSquare p q) := by
  apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop

private theorem mixSquare_zero (p q : Square) : mixSquare p q 0 = p := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [mixSquare, mixCoord]

private theorem triangleX_mix (c : Cell j) (p q : Square) (t : Interval) :
    triangleX c (mixSquare p q t) = (1 - t.val) * triangleX c p + t.val * triangleX c q := by
  unfold triangleX gridX mixSquare mixCoord
  split <;> ring

private theorem triangleY_mix (c : Cell j) (p q : Square) (t : Interval) :
    triangleY c (mixSquare p q t) = (1 - t.val) * triangleY c p + t.val * triangleY c q := by
  unfold triangleY gridY mixSquare mixCoord
  split <;> ring

/-- Every boundary point is approached by the segment to any interior
point, so the closed triangle is exactly the closure of the open one. -/
theorem closure_squareFace (c : Cell j) : closure (squareFace c) = closedFace c := by
  refine subset_antisymm (closure_minimal ?_ (closedFace_closed c)) ?_
  · intro p hp
    obtain ⟨hx, hy, hs⟩ := (squareFace_simplex c p).mp hp
    exact ⟨hx.le, hy.le, hs.le⟩
  · intro p hp
    obtain ⟨z, hz⟩ := planeFace_nonempty c
    obtain ⟨q, hq⟩ := planeFace_range c hz
    have hqi : squarePlane q ∈ planeFace c := hq.symm ▸ hz
    obtain ⟨hqx, hqy, hqsum⟩ := (squareFace_simplex c q).mp hqi
    have hsub : mixSquare p q '' arcInterior ⊆ squareFace c := by
      rintro _ ⟨t, ht, rfl⟩
      have ht₀ : 0 < t.val := ht.1
      have ht₁ : 0 ≤ 1 - t.val := sub_nonneg.mpr ht.2.le
      rw [squareFace_simplex, triangleX_mix, triangleY_mix]
      refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg ht₁ hp.1) (mul_pos ht₀ hqx),
        add_pos_of_nonneg_of_pos (mul_nonneg ht₁ hp.2.1) (mul_pos ht₀ hqy), ?_⟩
      calc
        _ = (1 - t.val) * (triangleX c p + triangleY c p) +
              t.val * (triangleX c q + triangleY c q) := by ring
        _ < (1 - t.val) * 1 + t.val * 1 := add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left hp.2.2 ht₁) (mul_lt_mul_of_pos_left hqsum ht₀)
        _ = 1 := by ring
    apply closure_mono hsub
    rw [closure_arcInterior_image (mixSquare_continuous p q)]
    exact ⟨0, mixSquare_zero _ _⟩

theorem frontier_face (c : Cell j) :
    frontier (face c) = kleinPoint '' (closedFace c \ squareFace c) := by
  rw [frontier, (face_isOpenDisc c).1.interior_eq]
  change closure (kleinPoint '' squareFace c) \ kleinPoint '' squareFace c = _
  rw [continuous_kleinPoint.isClosedMap.closure_image_eq_of_continuous continuous_kleinPoint,
    closure_squareFace]
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hx⟩
    exact ⟨p, ⟨hp, fun h => hx ⟨p, h, rfl⟩⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hq⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, fun h => hq
      ((kleinPoint_image_preimage_interior (squareFace_strict c)).subset h)⟩

theorem closure_face (c : Cell j) : closure (face c) = kleinPoint '' closedFace c := by
  unfold face
  rw [continuous_kleinPoint.isClosedMap.closure_image_eq_of_continuous continuous_kleinPoint,
    closure_squareFace]

theorem closedFace_spec (c : Cell j) (p : Square) :
    p ∈ closedFace c ↔
      (c.1.1.val : ℝ) ≤ gridX j p ∧ gridX j p ≤ (c.1.1.val : ℝ) + 1 ∧
      (c.1.2.val : ℝ) ≤ gridY j p ∧ gridY j p ≤ (c.1.2.val : ℝ) + 1 ∧
      (if c.2 then 0 ≤ diagonalLevel c.1.1.val c.1.2.val (gridX j p) (gridY j p)
        else diagonalLevel c.1.1.val c.1.2.val (gridX j p) (gridY j p) ≤ 0) := by
  change (0 ≤ triangleX c p ∧ 0 ≤ triangleY c p ∧ triangleX c p + triangleY c p ≤ 1) ↔ _
  by_cases he : c.1.2.val % 2 = 0 <;> cases hs : c.2 <;>
    simp only [triangleX, triangleY, reversedX, diagonalLevel, he, hs, ite_true, ite_false,
      Bool.false_eq_true, Bool.not_true, Bool.not_false]
  all_goals
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
      exact ⟨by linarith, by linarith, by linarith⟩

/-- Each closed mesh triangle injects into the quotient. Its containing
rectangle meets at most one side of each opposite pair. -/
theorem kleinPoint_injOn_closedFace (hj : 4 ≤ j) (c : Cell j) :
    InjOn kleinPoint (closedFace c) := by
  intro p hp q hq he
  obtain ⟨h,v,hh,hv,rfl⟩ := (kleinPoint_eq_iff p q).mp he
  obtain ⟨hp₁,hp₂,hp₃,hp₄,_⟩ := (closedFace_spec c p).mp hp
  obtain ⟨hq₁,hq₂,hq₃,hq₄,_⟩ := (closedFace_spec c (kleinFlip h v p)).mp hq
  have hj' : (4 : ℝ) ≤ j := by exact_mod_cast hj
  cases v
  · cases h
    · rfl
    · have heq : (gridX j p = 0 ∧ gridX j (kleinFlip true false p) = j) ∨
          (gridX j p = j ∧ gridX j (kleinFlip true false p) = 0) := by
        rcases hh rfl with hx | hx
        · exact Or.inl (by simp [gridX, kleinFlip, hx])
        · exact Or.inr (by simp [gridX, kleinFlip, hx])
      rcases heq with ⟨hp,hq⟩ | ⟨hp,hq⟩ <;>
        rw [hp] at hp₁ hp₂ <;> rw [hq] at hq₁ hq₂ <;> linarith
  · have heq : (gridY j p = 0 ∧ gridY j (kleinFlip h true p) = 2 * (j : ℝ)) ∨
        (gridY j p = 2 * (j : ℝ) ∧ gridY j (kleinFlip h true p) = 0) := by
      rcases hv rfl with hy | hy
      · exact Or.inl (by simp [gridY, kleinFlip, hy])
      · exact Or.inr (by simp [gridY, kleinFlip, hy])
    rcases heq with ⟨hp,hq⟩ | ⟨hp,hq⟩ <;>
      rw [hp] at hp₃ hp₄ <;> rw [hq] at hq₃ hq₄ <;> linarith

/-- The closure of every open mesh triangle is a closed topological disc,
including the triangles incident with the seams. -/
theorem closedDisc_closure_face (hj : 4 ≤ j) (c : Cell j) :
    IsClosedDisc (closure (face c)) := by
  have hEmb := squarePlane_continuous.isClosedEmbedding squarePlane_injective
  have himage : squarePlane '' squareFace c = planeFace c :=
    image_preimage_eq_of_subset (planeFace_range c)
  have hclosure : squarePlane '' closedFace c = closure (planeFace c) := by
    rw [← closure_squareFace, ← hEmb.closure_image_eq, himage]
  have hb := (isCompact_range squarePlane_continuous).isBounded.subset (planeFace_range c)
  have hn : (interior (planeFace c)).Nonempty := by
    rw [(planeFace_open c).interior_eq]
    exact planeFace_nonempty c
  obtain ⟨e,_,he,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (planeFace_convex c) hn hb
  let h₁ : closure (planeFace c) ≃ₜ ClosedUnitDisc :=
    (e.image _).trans (Homeomorph.setCongr he)
  let h₂ : closedFace c ≃ₜ closure (planeFace c) :=
    (hEmb.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hclosure)
  let f : closedFace c → SurfaceKind.klein.Space := kleinPoint ∘ Subtype.val
  let : CompactSpace (closedFace c) := isCompact_iff_compactSpace.mp
    (closedFace_closed c).isCompact
  have hfc : Continuous f := continuous_kleinPoint.comp continuous_subtype_val
  have hf : IsEmbedding f := (hfc.isClosedEmbedding (fun _ _ heq => Subtype.ext
      (kleinPoint_injOn_closedFace hj c (Subtype.property _) (Subtype.property _) heq))).isEmbedding
  have hr : range f = closure (face c) := by
    rw [closure_face]
    simp [f, range_comp]
  exact ⟨h₁.symm.trans (h₂.symm.trans (hf.toHomeomorph.trans (Homeomorph.setCongr hr)))⟩

/-- The closed cells cover the surface, including the seam points. -/
theorem closedFaces_cover (hj : 0 < j) : (⋃ c : Cell j, closure (face c)) = univ := by
  refine subset_antisymm (subset_univ _) ?_
  intro z _
  obtain ⟨p, hpx, hpy, rfl⟩ := kleinPoint_exists_halfOpen z
  let x := gridX j p
  let y := gridY j p
  have hx0 : 0 ≤ x := mul_nonneg p.1.property.1 (by positivity)
  have hy0 : 0 ≤ y := mul_nonneg p.2.property.1 (by positivity)
  have hxlt : x < j := by
    have hlt := p.1.property.2.lt_of_ne (fun h => hpx (Subtype.ext h))
    calc
      x = p.1.val * (j : ℝ) := rfl
      _ < 1 * (j : ℝ) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = j := one_mul _
  have hylt : y < ↑(2 * j : ℕ) := by
    have hlt := p.2.property.2.lt_of_ne (fun h => hpy (Subtype.ext h))
    calc
      y = p.2.val * (↑(2 * j : ℕ) : ℝ) := rfl
      _ < 1 * (↑(2 * j : ℕ) : ℝ) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = ↑(2 * j : ℕ) := one_mul _
  let c : Fin j := ⟨⌊x⌋₊, (Nat.floor_lt hx0).mpr hxlt⟩
  let r : Fin (2 * j) := ⟨⌊y⌋₊, (Nat.floor_lt hy0).mpr hylt⟩
  have hx : (c.val : ℝ) ≤ x := Nat.floor_le hx0
  have hy : (r.val : ℝ) ≤ y := Nat.floor_le hy0
  rcases le_or_gt (diagonalLevel c.val r.val x y) 0 with hd | hd
  · refine mem_iUnion.mpr ⟨((c, r), false), ?_⟩
    rw [closure_face]
    exact ⟨p, (closedFace_spec _ p).2
      ⟨hx, (Nat.lt_floor_add_one _).le, hy, (Nat.lt_floor_add_one _).le, hd⟩, rfl⟩
  · refine mem_iUnion.mpr ⟨((c, r), true), ?_⟩
    rw [closure_face]
    exact ⟨p, (closedFace_spec _ p).2
      ⟨hx, (Nat.lt_floor_add_one _).le, hy, (Nat.lt_floor_add_one _).le, hd.le⟩, rfl⟩

/-- A point of the closed rectangle at the given horizontal and vertical
fractions of its side lengths. -/
def rectPoint (c : Cell j) (u v : Interval) : Square :=
  (scaled j (Nat.zero_lt_of_lt c.1.1.isLt) (c.1.1.val + u.val)
    ⟨add_nonneg (Nat.cast_nonneg _) u.property.1, by
      have h : (c.1.1.val : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt c.1.1.isLt
      exact (add_le_add (le_refl (c.1.1.val : ℝ)) u.property.2).trans h⟩,
   scaled (2 * j) (Nat.zero_lt_of_lt c.1.2.isLt) (c.1.2.val + v.val)
    ⟨add_nonneg (Nat.cast_nonneg _) v.property.1, by
      have h : (c.1.2.val : ℝ) + 1 ≤ ↑(2 * j : ℕ) := by
        exact_mod_cast Nat.succ_le_of_lt c.1.2.isLt
      exact (add_le_add (le_refl (c.1.2.val : ℝ)) v.property.2).trans h⟩)

theorem gridX_rectPoint (c : Cell j) (u v : Interval) :
    gridX j (rectPoint c u v) = c.1.1.val + u.val :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt c.1.1.isLt)))

theorem gridY_rectPoint (c : Cell j) (u v : Interval) :
    gridY j (rectPoint c u v) = c.1.2.val + v.val :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt c.1.2.isLt)))

def localPoint (c : Cell j) (u v : Interval) : Square :=
  rectPoint c (intervalFlip (reversedX c) u) (intervalFlip c.2 v)

private theorem triangleX_local (c : Cell j) (u v : Interval) :
    triangleX c (localPoint c u v) = u.val := by
  unfold triangleX localPoint
  rw [gridX_rectPoint]
  cases reversedX c <;> simp [unitInterval.coe_symm_eq]

private theorem triangleY_local (c : Cell j) (u v : Interval) :
    triangleY c (localPoint c u v) = v.val := by
  unfold triangleY localPoint
  rw [gridY_rectPoint]
  cases c.2 <;> simp [unitInterval.coe_symm_eq]

private theorem localPoint_recover (c : Cell j) {p : Square} (hx : triangleX c p ∈ Icc 0 1)
    (hy : triangleY c p ∈ Icc 0 1) :
    localPoint c ⟨triangleX c p, hx⟩ ⟨triangleY c p, hy⟩ = p := by
  apply gridCoords_eq (Nat.zero_lt_of_lt c.1.1.isLt)
  · unfold localPoint
    rw [gridX_rectPoint]
    cases h : reversedX c <;> simp [triangleX, h, unitInterval.coe_symm_eq]
    ring
  · unfold localPoint
    rw [gridY_rectPoint]
    cases h : c.2 <;> simp [triangleY, h, unitInterval.coe_symm_eq]
    ring

/-- In local triangle coordinates, the boundary consists of the two
coordinate sides and the segment where the sum of the coordinates is one. -/
theorem closedFace_boundary (c : Cell j) :
    closedFace c \ squareFace c =
      range (fun t => localPoint c t 0) ∪ range (fun t => localPoint c 0 t) ∪
        range (fun t => localPoint c (unitInterval.symm t) t) := by
  ext p
  constructor
  · rintro ⟨⟨hx, hy, hs⟩, hn⟩
    let a : Interval := ⟨triangleX c p, hx, by linarith⟩
    let b : Interval := ⟨triangleY c p, hy, by linarith⟩
    have h : localPoint c a b = p := localPoint_recover c a.property b.property
    have cases' : triangleX c p = 0 ∨ triangleY c p = 0 ∨ triangleX c p + triangleY c p = 1 := by
      by_contra! hd
      exact hn ((squareFace_simplex c p).mpr ⟨hx.lt_of_ne (Ne.symm hd.1),
        hy.lt_of_ne (Ne.symm hd.2.1), hs.lt_of_ne hd.2.2⟩)
    rcases cases' with ha | hb | hs'
    · have ha' : a = 0 := Subtype.ext ha
      exact Or.inl (Or.inr ⟨b, ha' ▸ h⟩)
    · have hb' : b = 0 := Subtype.ext hb
      exact Or.inl (Or.inl ⟨a, hb' ▸ h⟩)
    · have hsym : a = unitInterval.symm b := by
        apply Subtype.ext
        change triangleX c p = 1 - triangleY c p
        linarith
      exact Or.inr ⟨b, by simpa only [hsym] using h⟩
  · rintro ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · simp [closedFace, squareFace_simplex, triangleX_local, triangleY_local, t.property.1, t.property.2]
    · simp [closedFace, squareFace_simplex, triangleX_local, triangleY_local, t.property.1, t.property.2]
    · have he : (unitInterval.symm t).val + t.val = 1 := sub_add_cancel _ _
      rw [mem_sdiff, squareFace_simplex, triangleX_local, triangleY_local, he, lt_self_iff_false]
      have h : localPoint c (unitInterval.symm t) t ∈ closedFace c := by
        unfold closedFace
        rw [mem_ofPred_eq, triangleX_local, triangleY_local, he]
        exact ⟨(unitInterval.symm t).property.1, t.property.1, le_rfl⟩
      simp [h]

def bitNat (b : Bool) : ℕ := if b then 1 else 0

def bitPoint (b : Bool) : Interval := if b then 1 else 0

private theorem bitPoint_val (b : Bool) : (bitPoint b).val = bitNat b := by
  cases b <;> simp [bitPoint, bitNat]

private theorem bitPoint_flip (a b : Bool) : intervalFlip a (bitPoint b) = bitPoint (a ^^ b) := by
  cases a <;> cases b <;> simp [bitPoint]

def corner (c : Cell j) (a b : Bool) : Vertex j :=
  canonicalVertex (Nat.zero_lt_of_lt c.1.1.isLt)
    (c.1.1.val + bitNat (reversedX c ^^ a)) (c.1.2.val + bitNat (c.2 ^^ b))

theorem localPoint_corner (c : Cell j) (a b : Bool) :
    kleinPoint (localPoint c (bitPoint a) (bitPoint b)) =
      vertexPoint (Nat.zero_lt_of_lt c.1.1.isLt) (corner c a b) := by
  have hc : c.1.1.val + bitNat (reversedX c ^^ a) ≤ j := by
    have := c.1.1.isLt
    unfold bitNat
    split <;> omega
  have hr : c.1.2.val + bitNat (c.2 ^^ b) ≤ 2 * j := by
    have := c.1.2.isLt
    unfold bitNat
    split <;> omega
  let hj : 0 < j := Nat.zero_lt_of_lt c.1.1.isLt
  refine (congrArg kleinPoint
    (show localPoint c (bitPoint a) (bitPoint b) =
      gridPoint hj _ _ hc hr from ?_)).trans (gridPoint_normalises hj hc hr)
  unfold localPoint
  rw [bitPoint_flip, bitPoint_flip]
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [rectPoint, gridPoint, scaled, bitPoint_val, Nat.cast_add]

def topRow (c : Cell j) : ℕ := c.1.2.val + bitNat c.2

def rightCol (c : Cell j) : ℕ := c.1.1.val + bitNat (reversedX c)

def horizontalSegment (c : Cell j) : Segment j :=
  (0, ⟨(if topRow c = 2 * j then j - (c.1.1.val + 1) else c.1.1.val) % j,
    Nat.mod_lt _ (Nat.zero_lt_of_lt c.1.1.isLt)⟩,
    ⟨topRow c % (2 * j), Nat.mod_lt _ (Nat.zero_lt_of_lt c.1.2.isLt)⟩)

def verticalSegment (c : Cell j) : Segment j :=
  (1, ⟨rightCol c % j, Nat.mod_lt _ (Nat.zero_lt_of_lt c.1.1.isLt)⟩, c.1.2)

def diagonalSegment (c : Cell j) : Segment j := (2, c.1)

def horizontalReverse (c : Cell j) : Bool :=
  if topRow c = 2 * j then !(reversedX c) else reversedX c

private theorem topRow_le (c : Cell j) : topRow c ≤ 2 * j := by
  have := c.1.2.isLt
  unfold topRow bitNat
  split <;> omega

private theorem rightCol_le (c : Cell j) : rightCol c ≤ j := by
  have := c.1.1.isLt
  unfold rightCol bitNat
  split <;> omega

private theorem local_horizontal_y (c : Cell j) (t : Interval) :
    gridY j (localPoint c t 0) = topRow c := by
  rw [localPoint, gridY_rectPoint]
  cases he : c.2 <;> simp [he, topRow, bitNat]

private theorem local_vertical_x (c : Cell j) (t : Interval) :
    gridX j (localPoint c 0 t) = rightCol c := by
  rw [localPoint, gridX_rectPoint]
  cases he : reversedX c <;> simp [he, rightCol, bitNat]

private theorem grid_horizontal (hj : 0 < j) (c : Vertex j) (t : Interval) :
    gridX j (squareArc hj (0, c) t) = c.1.val + t.val ∧
    gridY j (squareArc hj (0, c) t) = c.2.val := by
  rw [gridArc_x, gridArc_y]
  simp [startX, endX, endY, affine_const, affine_succ]

private theorem grid_vertical (hj : 0 < j) (c : Vertex j) (t : Interval) :
    gridX j (squareArc hj (1, c) t) = c.1.val ∧
    gridY j (squareArc hj (1, c) t) = c.2.val + t.val := by
  rw [gridArc_x, gridArc_y]
  simp [startX, endX, endY, affine_const, affine_succ]

theorem horizontal_match (c : Cell j) (t : Interval) :
    kleinPoint (localPoint c t 0) =
      arc (Nat.zero_lt_of_lt c.1.1.isLt) (horizontalSegment c) (intervalFlip (horizontalReverse c) t) := by
  let hp : 0 < j := Nat.zero_lt_of_lt c.1.1.isLt
  let p := localPoint c t 0
  let e := horizontalSegment c
  let s := intervalFlip (horizontalReverse c) t
  have hx : gridX j (squareArc hp e s) = e.2.1.val + s.val := (grid_horizontal hp e.2 s).1
  have hy : gridY j (squareArc hp e s) = e.2.2.val := (grid_horizontal hp e.2 s).2
  have hsy := local_horizontal_y c t
  rcases (topRow_le c).lt_or_eq with hr | hr
  · have hs : s = intervalFlip (reversedX c) t := by simp [s, horizontalReverse, hr.ne]
    have hi : e.2.1.val = c.1.1.val := by
      simp [e, horizontalSegment, hr.ne, Nat.mod_eq_of_lt c.1.1.isLt]
    have hj : e.2.2.val = topRow c := Nat.mod_eq_of_lt hr
    apply congrArg kleinPoint
    apply gridCoords_eq hp
    · rw [hx, hi, hs]
      exact gridX_rectPoint _ _ _
    · exact hsy.trans (hy.trans (congrArg Nat.cast hj)).symm
  · have hTop : p.2 = 1 := by
      apply Subtype.ext
      change p.2.val = 1
      apply mul_right_cancel₀ (show (↑(2 * j : ℕ) : ℝ) ≠ 0 by positivity)
      change gridY j p = 1 * ↑(2 * j : ℕ)
      rw [one_mul, hsy, hr]
    have hi : e.2.1.val = j - (c.1.1.val + 1) := by
      have hlt : j - (c.1.1.val + 1) < j := by omega
      simp [e, horizontalSegment, hr, Nat.mod_eq_of_lt hlt]
    have hcast : (↑(j - (c.1.1.val + 1)) : ℝ) = j - (c.1.1.val + 1) := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt c.1.1.isLt), Nat.cast_succ]
    have hj : e.2.2.val = 0 := by simp [e, horizontalSegment, hr]
    calc
      kleinPoint p = kleinPoint (p.1, 1) := congrArg kleinPoint (Prod.ext rfl hTop)
      _ = kleinPoint (unitInterval.symm p.1, 0) := kleinPoint_reflect_top _
      _ = arc hp e s := by
        apply congrArg kleinPoint
        apply gridCoords_eq hp
        · rw [hx, hi, hcast]
          have hpX := gridX_rectPoint c (intervalFlip (reversedX c) t) (intervalFlip c.2 0)
          change gridX j p = _ at hpX
          have hrel : gridX j (unitInterval.symm p.1, 0) = (j : ℝ) - gridX j p := by
            simp [gridX, unitInterval.coe_symm_eq]
            ring
          rw [hrel, hpX]
          cases hb : reversedX c <;> simp [s, horizontalReverse, hr, hb, unitInterval.coe_symm_eq] <;> ring
        · rw [hy, hj]
          simp [gridY]

theorem vertical_match (c : Cell j) (t : Interval) :
    kleinPoint (localPoint c 0 t) =
      arc (Nat.zero_lt_of_lt c.1.1.isLt) (verticalSegment c) (intervalFlip c.2 t) := by
  let hp : 0 < j := Nat.zero_lt_of_lt c.1.1.isLt
  let p := localPoint c 0 t
  let e := verticalSegment c
  let s := intervalFlip c.2 t
  have hx : gridX j (squareArc hp e s) = e.2.1.val := (grid_vertical hp e.2 s).1
  have hy : gridY j (squareArc hp e s) = e.2.2.val + s.val := (grid_vertical hp e.2 s).2
  have hsx := local_vertical_x c t
  have hsy : gridY j p = e.2.2.val + s.val := gridY_rectPoint _ _ _
  rcases (rightCol_le c).lt_or_eq with hr | hr
  · have hi : e.2.1.val = rightCol c := Nat.mod_eq_of_lt hr
    apply congrArg kleinPoint
    apply gridCoords_eq hp
    · exact hsx.trans (hx.trans (congrArg Nat.cast hi)).symm
    · exact hsy.trans hy.symm
  · have hRight : p.1 = 1 := by
      apply Subtype.ext
      change p.1.val = 1
      apply mul_right_cancel₀ (show (j : ℝ) ≠ 0 by positivity)
      change gridX j p = 1 * j
      rw [one_mul, hsx, hr]
    have hi : e.2.1.val = 0 := by simp [e, verticalSegment, hr]
    calc
      kleinPoint p = kleinPoint (1, p.2) := congrArg kleinPoint (Prod.ext hRight rfl)
      _ = kleinPoint (0, p.2) := kleinPoint_wrap_right _
      _ = arc hp e s := by
        apply congrArg kleinPoint
        apply gridCoords_eq hp
        · rw [hx, hi]
          simp [gridX]
        · exact hsy.trans hy.symm

theorem diagonal_match (c : Cell j) (t : Interval) :
    kleinPoint (localPoint c (unitInterval.symm t) t) =
      arc (Nat.zero_lt_of_lt c.1.1.isLt) (diagonalSegment c) (intervalFlip c.2 t) := by
  apply congrArg kleinPoint
  apply gridCoords_eq (Nat.zero_lt_of_lt c.1.1.isLt)
  · rw [localPoint, gridX_rectPoint, gridArc_x]
    by_cases he : c.1.2.val % 2 = 0 <;> cases hb : c.2 <;>
      simp [diagonalSegment, startX, endX, affine_succ, affine_succ_rev, reversedX, he, hb,
        unitInterval.coe_symm_eq]
  · rw [localPoint, gridY_rectPoint, gridArc_y]
    simp [diagonalSegment, endY, affine_succ]

private theorem image_side_match {hj : 0 < j} {e : Segment j} {side : Interval → Square}
    {backward : Bool} (hm : ∀ t, kleinPoint (side t) = arc hj e (intervalFlip backward t)) :
    kleinPoint '' range side = range (arc hj e) := by
  have hs : Function.Surjective (intervalFlip backward) := by
    intro u
    cases backward
    · exact ⟨u, rfl⟩
    · exact ⟨unitInterval.symm u, by simp⟩
  ext x
  constructor
  · rintro ⟨p, ⟨t, rfl⟩, rfl⟩
    exact ⟨intervalFlip backward t, (hm t).symm⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨t, rfl⟩ := hs u
    exact ⟨side t, ⟨t, rfl⟩, hm t⟩

private theorem edge_from_side {hj : 4 ≤ j} {e : Segment j} {side : Interval → Square}
    {backward : Bool} (hm : ∀ t, kleinPoint (side t) = arc (by omega) e (intervalFlip backward t))
    {a b : Vertex j} (ha : kleinPoint (side 0) = vertexPoint (by omega) a)
    (hb : kleinPoint (side 1) = vertexPoint (by omega) b) :
    (edgeEquiv hj e).val = s(a, b) := by
  rw [edgeEquiv_apply]
  have hp : 0 < j := by omega
  cases backward
  · have h₁ : first hp e = a := (vertexPoint hp).injective
      ((arc_at_first hp e).symm.trans ((hm 0).symm.trans ha))
    have h₂ : last hp e = b := (vertexPoint hp).injective
      ((arc_at_last hp e).symm.trans ((hm 1).symm.trans hb))
    rw [h₁, h₂]
  · have h₀ : kleinPoint (side 0) = arc hp e 1 := by simpa using hm 0
    have h₁ : kleinPoint (side 1) = arc hp e 0 := by simpa using hm 1
    have hfirst : first hp e = b := (vertexPoint hp).injective
      ((arc_at_first hp e).symm.trans (h₁.symm.trans hb))
    have hlast : last hp e = a := (vertexPoint hp).injective
      ((arc_at_last hp e).symm.trans (h₀.symm.trans ha))
    rw [hfirst, hlast, Sym2.eq_swap]

theorem horizontal_ends (hj : 4 ≤ j) (c : Cell j) :
    (edgeEquiv hj (horizontalSegment c)).val = s(corner c false false, corner c true false) :=
  edge_from_side (horizontal_match c)
    (by simpa [bitPoint] using localPoint_corner c false false)
    (by simpa [bitPoint] using localPoint_corner c true false)

theorem vertical_ends (hj : 4 ≤ j) (c : Cell j) :
    (edgeEquiv hj (verticalSegment c)).val = s(corner c false false, corner c false true) :=
  edge_from_side (vertical_match c)
    (by simpa [bitPoint] using localPoint_corner c false false)
    (by simpa [bitPoint] using localPoint_corner c false true)

theorem diagonal_ends (hj : 4 ≤ j) (c : Cell j) :
    (edgeEquiv hj (diagonalSegment c)).val = s(corner c true false, corner c false true) :=
  edge_from_side (diagonal_match c)
    (by simpa [bitPoint] using localPoint_corner c true false)
    (by simpa [bitPoint] using localPoint_corner c false true)

private theorem closure_drawn_edge (hj : 4 ≤ j) (e : Segment j) :
    closure ((drawing hj).edge (edgeEquiv hj e)).val = range (arc (by omega) e) := by
  change closure (arc (by omega) ((edgeEquiv hj).symm (edgeEquiv hj e)) '' arcInterior) = _
  rw [Equiv.symm_apply_apply, closure_arcInterior_image (arc_continuous (by omega) e)]

theorem frontier_face_edges (hj : 4 ≤ j) (c : Cell j) :
    frontier (face c) =
      closure ((drawing hj).edge (edgeEquiv hj (horizontalSegment c))).val ∪
      closure ((drawing hj).edge (edgeEquiv hj (verticalSegment c))).val ∪
      closure ((drawing hj).edge (edgeEquiv hj (diagonalSegment c))).val := by
  rw [frontier_face, closedFace_boundary, image_union, image_union,
    image_side_match (horizontal_match c), image_side_match (vertical_match c),
    image_side_match (diagonal_match c), closure_drawn_edge, closure_drawn_edge, closure_drawn_edge]

/-- The explicit Klein-bottle mesh is a cellular triangulation, including
the triangles at the two identified seams. -/
theorem triangulates (hj : 4 ≤ j) : Triangulates (drawing hj) := by
  refine ⟨drawing_twoCell hj, ?_⟩
  intro F hF
  rw [drawing_regions hj] at hF
  obtain ⟨c, rfl⟩ := hF
  let a := corner c false false
  let b := corner c true false
  let d := corner c false true
  let ab := edgeEquiv hj (horizontalSegment c)
  let bd := edgeEquiv hj (diagonalSegment c)
  let da := edgeEquiv hj (verticalSegment c)
  have hab : ab.val = s(a, b) := horizontal_ends hj c
  have hbd : bd.val = s(b, d) := diagonal_ends hj c
  have hda : da.val = s(d, a) := (vertical_ends hj c).trans (Sym2.eq_swap ..)
  have distinct {x y : Vertex j} (e : (kleinMesh j).edgeSet) (he : e.val = s(x, y)) : x ≠ y := by
    have h := e.property
    rw [he] at h
    exact (show (kleinMesh j).Adj x y from h).ne
  refine ⟨a, b, d, ab, bd, da, distinct ab hab, distinct bd hbd, distinct da hda, hab, hbd, hda, ?_⟩
  rw [frontier_face_edges hj c]
  dsimp only [ab, bd, da]
  ac_rfl

end

end Paper2.Surfaces.KleinSquareMesh
