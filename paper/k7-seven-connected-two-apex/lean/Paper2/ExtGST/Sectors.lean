module

public import GraphMinor.Surface.ArcTools
public import GraphMinor.Surface.ChartCells
public import GraphMinor.Surface.PlaneDisc
public import GraphMinor.Surface.SurfaceGraph

@[expose] public section

namespace Paper2.ExtGST

open Set GraphMinor Surface

private theorem inter_eq_singleton_of_arc {P I A : Set ℂ} {x y : ℂ}
    (hPI : P ∩ I = {x}) (hAI : A ⊆ I) (hxP : x ∈ P)
    (hA : IsLineWithEnds A x y) : P ∩ A = {x} :=
  subset_antisymm (hPI ▸ inter_subset_inter_right _ hAI)
    (singleton_subset_iff.2 ⟨hxP, hA.left_mem⟩)

/-- Two disjoint proper rungs joined by an arc of the inner rim give a
cross-cut of the outer rim. Its sides are Jordan domains. -/
theorem annular_crosscut {F I P Q A : Set ℂ} {a b s t : ℂ}
    (hF : IsOArc F) (ha : a ∈ F) (hb : b ∈ F)
    (hP : IsLineWithEnds P a s) (hQ : IsLineWithEnds Q b t)
    (hA : IsLineWithEnds A s t) (hAI : A ⊆ I) (hIF : I ⊆ inner F)
    (hPI : P ∩ I = {s}) (hQI : Q ∩ I = {t}) (hPQ : Disjoint P Q)
    (hPF : P \ {a} ⊆ inner F) (hQF : Q \ {b} ⊆ inner F) :
    ∃ J₁ J₂ : Set ℂ, IsOArc J₁ ∧ IsOArc J₂ ∧
      J₁ ⊆ F ∪ (P ∪ A ∪ Q) ∧ J₂ ⊆ F ∪ (P ∪ A ∪ Q) ∧
      inner J₁ ⊆ inner F ∧ inner J₂ ⊆ inner F ∧
      Disjoint (inner J₁) (inner J₂) ∧
      inner F \ (P ∪ A ∪ Q) = inner J₁ ∪ inner J₂ := by
  obtain ⟨φ⟩ := hF
  have haP := hP.left_mem
  have hbQ := hQ.left_mem
  have hab : a ≠ b := fun he => disjoint_left.1 hPQ haP (he.symm ▸ hbQ)
  have hPA := inter_eq_singleton_of_arc hPI hAI hP.right_mem hA
  have hQA := inter_eq_singleton_of_arc hQI hAI hQ.right_mem hA.symm
  have hPAQ : (P ∪ A) ∩ Q = {t} := by
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hPQ, empty_union, inter_comm]
    exact hQA
  have hC : IsLineWithEnds (P ∪ A ∪ Q) a b := (hP.union hA hPA).union hQ.symm hPAQ
  obtain ⟨e, he, hE, h0, h1⟩ := hC.exists_arc
  have heIn (r : unitInterval) (hr0 : r ≠ 0) (hr1 : r ≠ 1) : e r ∈ inner F := by
    have hne₀ : e r ≠ a := fun h => hr0 (he.2 (h.trans h0.symm))
    have hne₁ : e r ≠ b := fun h => hr1 (he.2 (h.trans h1.symm))
    have hr : e r ∈ P ∪ A ∪ Q := hE ▸ mem_range_self r
    rcases hr with (hr | hr) | hr
    · exact hPF ⟨hr, hne₀⟩
    · exact hIF (hAI hr)
    · exact hQF ⟨hr, hne₁⟩
  obtain ⟨f, g, cut⟩ := exists_isCut φ he (by simpa [h0, h1] using hab)
    (h0.symm ▸ ha) (h1.symm ▸ hb) heIn
  have theta := cut.isTheta (isJordanParts φ)
  refine ⟨side f e, side g e, cut.oArc_side, cut.symm.oArc_side, ?_, ?_,
    theta.inner_subset₁, theta.symm.inner_subset₁, theta.disjoint_inner, ?_⟩
  · exact union_subset_union (cut.union ▸ subset_union_left) hE.subset
  · exact union_subset_union (cut.union ▸ subset_union_right) hE.subset
  · rw [← hE]
    exact theta.inner_sdiff

private theorem theta_of_lines {A B C : Set ℂ} {s t : ℂ}
    (hF : IsOArc (A ∪ B)) (ha : IsLineWithEnds A s t) (hb : IsLineWithEnds B s t)
    (hc : IsLineWithEnds C s t) (hst : s ≠ t) (hAB : A ∩ B ⊆ {s, t})
    (hin : C \ {s, t} ⊆ inner (A ∪ B)) :
    IsTheta (A ∪ B) (A ∪ C) (B ∪ C) A B C s t ∧
      IsOArc (A ∪ C) ∧ IsOArc (B ∪ C) := by
  obtain ⟨φ⟩ := hF
  obtain ⟨a, ha, ra, a₀, a₁⟩ := ha.exists_arc
  obtain ⟨b, hb, rb, b₀, b₁⟩ := hb.exists_arc
  obtain ⟨c, hc, rc, c₀, c₁⟩ := hc.exists_arc
  have cut : IsCut (A ∪ B) a b c := by
    refine ⟨ha, hb, hc, a₀.trans c₀.symm, a₁.trans c₁.symm, b₀.trans c₀.symm,
      b₁.trans c₁.symm, by simpa only [c₀, c₁], by rw [ra, rb], ?_, ?_⟩
    · intro x y hxy
      have hx : a x ∈ ({s, t} : Set ℂ) := hAB
        ⟨ra ▸ mem_range_self x, rb ▸ hxy.symm ▸ mem_range_self y⟩
      rcases hx with hx | hx
      · have hx' : a x = s := hx
        exact Or.inl ⟨ha.2 (hx'.trans a₀.symm), hb.2 (hxy.symm.trans (hx'.trans b₀.symm))⟩
      · have hx' := mem_singleton_iff.1 hx
        exact Or.inr ⟨ha.2 (hx'.trans a₁.symm), hb.2 (hxy.symm.trans (hx'.trans b₁.symm))⟩
    · intro r hr₀ hr₁
      refine hin ⟨rc ▸ mem_range_self r, ?_⟩
      rintro (he | he)
      · exact hr₀ (hc.2 ((show c r = s from he).trans c₀.symm))
      · exact hr₁ (hc.2 ((mem_singleton_iff.1 he).trans c₁.symm))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [side, ra, rb, rc, c₀, c₁] using cut.isTheta (isJordanParts φ)
  · rw [← ra, ← rc]
    exact cut.oArc_side
  · rw [← rb, ← rc]
    exact cut.symm.oArc_side

/-- The boundary of an annular sector formed by two rim arcs and two rungs. -/
def sectorBoundary (O U P Q : Set ℂ) : Set ℂ := O ∪ (P ∪ U ∪ Q)

/-- The two sectors determined by a pair of disjoint proper rungs, with
their corresponding rim arcs. -/
structure AnnularSectorPartition (F I P Q : Set ℂ) (a b s t : ℂ) where
  outerArc : Bool → Set ℂ
  innerArc : Bool → Set ℂ
  outer_line : ∀ k, IsLineWithEnds (outerArc k) a b
  inner_line : ∀ k, IsLineWithEnds (innerArc k) s t
  outer_cover : outerArc false ∪ outerArc true = F
  inner_cover : innerArc false ∪ innerArc true = I
  outer_meet : outerArc false ∩ outerArc true ⊆ {a, b}
  inner_meet : innerArc false ∩ innerArc true ⊆ {s, t}
  boundary_jordan : ∀ k, IsOArc (sectorBoundary (outerArc k) (innerArc k) P Q)
  inside_disjoint : Disjoint
    (inner (sectorBoundary (outerArc false) (innerArc false) P Q))
    (inner (sectorBoundary (outerArc true) (innerArc true) P Q))
  inside_cover : inner F \ (closedInner I ∪ P ∪ Q) =
    inner (sectorBoundary (outerArc false) (innerArc false) P Q) ∪
    inner (sectorBoundary (outerArc true) (innerArc true) P Q)

namespace AnnularSectorPartition

variable {F I P Q : Set ℂ} {a b s t : ℂ}

/-- The chosen sector boundary. -/
def boundary (K : AnnularSectorPartition F I P Q a b s t) (k : Bool) : Set ℂ :=
  sectorBoundary (K.outerArc k) (K.innerArc k) P Q

theorem outerArc_subset (K : AnnularSectorPartition F I P Q a b s t) (k : Bool) :
    K.outerArc k ⊆ F := by
  cases k
  · exact (subset_union_left : K.outerArc false ⊆ _).trans K.outer_cover.subset
  · exact (subset_union_right : K.outerArc true ⊆ _).trans K.outer_cover.subset

theorem innerArc_subset (K : AnnularSectorPartition F I P Q a b s t) (k : Bool) :
    K.innerArc k ⊆ I := by
  cases k
  · exact (subset_union_left : K.innerArc false ⊆ _).trans K.inner_cover.subset
  · exact (subset_union_right : K.innerArc true ⊆ _).trans K.inner_cover.subset

theorem boundary_subset (K : AnnularSectorPartition F I P Q a b s t) (k : Bool) :
    K.boundary k ⊆ F ∪ I ∪ P ∪ Q := by
  rw [boundary, sectorBoundary, show F ∪ I ∪ P ∪ Q = F ∪ (P ∪ I ∪ Q) from by ac_rfl]
  exact union_subset_union (K.outerArc_subset k)
    (union_subset_union (union_subset_union subset_rfl (K.innerArc_subset k)) subset_rfl)

theorem inside_subset (K : AnnularSectorPartition F I P Q a b s t) (k : Bool) :
    inner (K.boundary k) ⊆ inner F \ (closedInner I ∪ P ∪ Q) := by
  rw [K.inside_cover]
  cases k
  · exact subset_union_left
  · exact subset_union_right

end AnnularSectorPartition

/-- Removing two disjoint proper rungs from the open annulus leaves
the two Jordan domains bounded by arcs of the rims and the rungs. -/
theorem exists_annular_sector_partition {F I P Q : Set ℂ} {a b s t : ℂ}
    (hF : IsOArc F) (hI : IsOArc I) (ha : a ∈ F) (hb : b ∈ F)
    (hP : IsLineWithEnds P a s) (hQ : IsLineWithEnds Q b t)
    (hs : s ∈ I) (ht : t ∈ I) (hIin : closedInner I ⊆ inner F)
    (hPI : P ∩ I = {s}) (hQI : Q ∩ I = {t}) (hPQ : Disjoint P Q)
    (hPF : P \ {a} ⊆ inner F) (hQF : Q \ {b} ⊆ inner F) :
    Nonempty (AnnularSectorPartition F I P Q a b s t) := by
  obtain ⟨φ⟩ := hF
  obtain ⟨ψ⟩ := hI
  have hab : a ≠ b := fun eq => disjoint_left.1 hPQ hP.left_mem (eq.symm ▸ hQ.left_mem)
  have hst : s ≠ t := fun eq => disjoint_left.1 hPQ hP.right_mem (eq.symm ▸ hQ.right_mem)
  obtain ⟨f, g, hf, hg, hf₀, hf₁, hg₀, hg₁, hfg, hfgMeets⟩ := exists_two_arcs φ ha hb hab
  obtain ⟨u, v, hu, hv, hu₀, hu₁, hv₀, hv₁, huv, huvMeets⟩ := exists_two_arcs ψ hs ht hst
  let U := range u
  let V := range v
  let C := P ∪ U ∪ Q
  have hU : IsLineWithEnds U s t := by simpa only [hu₀, hu₁] using hu.isLineWithEnds
  have hV : IsLineWithEnds V s t := by simpa only [hv₀, hv₁] using hv.isLineWithEnds
  have hUI : U ⊆ I := huv ▸ subset_union_left
  have hVI : V ⊆ I := huv ▸ subset_union_right
  have hUV : U ∩ V ⊆ {s, t} := by
    rintro _ ⟨⟨i, rfl⟩, j, hji⟩
    rcases huvMeets i j hji.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl hu₀
    · exact Or.inr hu₁
  have hPU := inter_eq_singleton_of_arc hPI hUI hP.right_mem hU
  have hQU := inter_eq_singleton_of_arc hQI hUI hQ.right_mem hU.symm
  have hPUQ : (P ∪ U) ∩ Q = {t} := by
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hPQ, empty_union, inter_comm]
    exact hQU
  have hC : IsLineWithEnds C a b := (hP.union hU hPU).union hQ.symm hPUQ
  have hCin : C \ {a, b} ⊆ inner F := by
    rintro x ⟨(hx | hx) | hx, hxoff⟩
    · exact hPF ⟨hx, fun he => hxoff (Or.inl he)⟩
    · exact hIin (Or.inr (hUI hx))
    · exact hQF ⟨hx, fun he => hxoff (Or.inr he)⟩
  have hfg' : range f ∩ range g ⊆ {a, b} := by
    rintro _ ⟨⟨i, rfl⟩, j, hji⟩
    rcases hfgMeets i j hji.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl hf₀
    · exact Or.inr hf₁
  obtain ⟨T, hJ₁, hJ₂⟩ := theta_of_lines (A := range f) (B := range g) (C := C)
    (hfg.symm ▸ (show IsOArc F from ⟨φ⟩)) (by simpa only [hf₀, hf₁] using hf.isLineWithEnds)
    (by simpa only [hg₀, hg₁] using hg.isLineWithEnds) hC hab hfg'
    (hfg.symm ▸ hCin)
  have theta : IsTheta F (range f ∪ C) (range g ∪ C) (range f) (range g) C a b := hfg ▸ T
  have hVin : V \ {s, t} ⊆ inner (range f ∪ C) ∪ inner (range g ∪ C) := by
    rw [← theta.inner_sdiff]
    rintro x ⟨hx, hne⟩
    refine ⟨hIin (Or.inr (hVI hx)), ?_⟩
    rintro ((hxP | hxU) | hxQ)
    · have hxs : x ∈ P ∩ I := ⟨hxP, hVI hx⟩
      rw [hPI] at hxs
      exact hne (Or.inl (mem_singleton_iff.1 hxs))
    · exact hne (hUV ⟨hxU, hx⟩)
    · have hxt : x ∈ Q ∩ I := ⟨hxQ, hVI hx⟩
      rw [hQI] at hxt
      exact hne (Or.inr hxt)
  have hside := hV.isPreconnected_diff.subset_or_subset theta.parts₁.isOpen_inner
    theta.parts₂.isOpen_inner theta.disjoint_inner hVin
  have finish {O₁ O₂ : Set ℂ} (theta : IsTheta F (O₁ ∪ C) (O₂ ∪ C) O₁ O₂ C a b)
      (hO₁arc : IsOArc (O₁ ∪ C)) (hO₂arc : IsOArc (O₂ ∪ C))
      (hO₁ : IsLineWithEnds O₁ a b) (hO₂ : IsLineWithEnds O₂ a b)
      (hVin : V \ {s, t} ⊆ inner (O₂ ∪ C)) :
      Nonempty (AnnularSectorPartition F I P Q a b s t) := by
    let M := P ∪ O₂ ∪ Q
    have hO₂F : O₂ ⊆ F := theta.eq.symm ▸ subset_union_right
    have hPO : P ∩ O₂ = {a} := by
      refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨hP.left_mem, hO₂.left_mem⟩)
      rintro x ⟨hxP, hxO⟩
      by_contra hne
      exact (hPF ⟨hxP, hne⟩).1 (hO₂F hxO)
    have hOQ : O₂ ∩ Q = {b} := by
      refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨hO₂.right_mem, hQ.left_mem⟩)
      rintro x ⟨hxO, hxQ⟩
      by_contra hne
      exact (hQF ⟨hxQ, hne⟩).1 (hO₂F hxO)
    have hPOQ : (P ∪ O₂) ∩ Q = {b} := by
      rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hPQ, empty_union, hOQ]
    have hM : IsLineWithEnds M s t := (hP.symm.union hO₂ hPO).union hQ hPOQ
    have hUM : U ∩ M ⊆ {s, t} := by
      rintro x ⟨hxU, (hxP | hxO) | hxQ⟩
      · have hxs : x ∈ P ∩ I := ⟨hxP, hUI hxU⟩
        rw [hPI] at hxs
        exact Or.inl (mem_singleton_iff.1 hxs)
      · exact ((hIin (Or.inr (hUI hxU))).1 (hO₂F hxO)).elim
      · have hxt : x ∈ Q ∩ I := ⟨hxQ, hUI hxU⟩
        rw [hQI] at hxt
        exact Or.inr hxt
    have hEq : U ∪ M = O₂ ∪ C := by
      ext x
      simp only [M, C, mem_union]
      tauto
    obtain ⟨T', _, hJ⟩ := theta_of_lines (hEq.symm ▸ hO₂arc)
      hU hM hV hst hUM (hEq.symm ▸ hVin)
    have theta' : IsTheta (O₂ ∪ C) I (M ∪ V) U M V s t := hEq ▸ huv ▸ T'
    have hbd₀ : sectorBoundary O₁ U P Q = O₁ ∪ C := rfl
    have hbd₁ : sectorBoundary O₂ V P Q = M ∪ V := by
      dsimp only [sectorBoundary, M]
      ac_rfl
    refine ⟨{
      outerArc := fun k => if k then O₂ else O₁
      innerArc := fun k => if k then V else U
      outer_line := fun k => by cases k; exact hO₁; exact hO₂
      inner_line := fun k => by cases k; exact hU; exact hV
      outer_cover := theta.eq.symm
      inner_cover := huv
      outer_meet := theta.meet
      inner_meet := hUV
      boundary_jordan := ?_
      inside_disjoint := ?_
      inside_cover := ?_ }⟩
    · intro k
      cases k
      · change IsOArc (sectorBoundary O₁ U P Q)
        exact hbd₀.symm ▸ hO₁arc
      · change IsOArc (sectorBoundary O₂ V P Q)
        exact hbd₁.symm ▸ hJ
    · change Disjoint (inner (sectorBoundary O₁ U P Q)) (inner (sectorBoundary O₂ V P Q))
      rw [hbd₀, hbd₁]
      exact theta.disjoint_inner.mono_right theta'.symm.inner_subset₁
    · change inner F \ (closedInner I ∪ P ∪ Q) =
        inner (sectorBoundary O₁ U P Q) ∪ inner (sectorBoundary O₂ V P Q)
      rw [hbd₀, hbd₁]
      have hVoff : Disjoint (inner (O₁ ∪ C)) V := by
        refine disjoint_left.2 fun x hx hxV => ?_
        by_cases he : x ∈ ({s, t} : Set ℂ)
        · have hc : x ∈ C := by
            rcases he with rfl | he
            · exact Or.inl (Or.inl hP.right_mem)
            · obtain rfl := mem_singleton_iff.1 he
              exact Or.inr hQ.right_mem
          exact hx.1 (Or.inr hc)
        · exact disjoint_left.1 theta.disjoint_inner hx (hVin ⟨hxV, he⟩)
      ext x
      have he₁ := Set.ext_iff.1 theta.inner_sdiff x
      have he₂ := Set.ext_iff.1 theta'.inner_sdiff x
      have he₃ := Set.ext_iff.1 huv x
      simp only [closedInner, C, mem_union, mem_sdiff] at he₁ he₂ he₃ ⊢
      constructor
      · rintro ⟨hxF, hout⟩
        have hxI : x ∉ I := fun hx => hout (Or.inl (Or.inl (Or.inr hx)))
        have hxc : ¬ ((x ∈ P ∨ x ∈ U) ∨ x ∈ Q) := by
          rintro ((hxP | hxU) | hxQ)
          · exact hout (Or.inl (Or.inr hxP))
          · exact hxI (he₃.1 (Or.inl hxU))
          · exact hout (Or.inr hxQ)
        rcases he₁.1 ⟨hxF, hxc⟩ with hx | hx
        · exact Or.inl hx
        · have hin := he₂.1 ⟨hx, fun h => hxI (he₃.1 (Or.inr h))⟩
          exact Or.inr (hin.resolve_left (fun h => hout (Or.inl (Or.inl (Or.inl h)))))
      · intro hx
        have hex : x ∈ inner (O₁ ∪ C) ∨ x ∈ inner (O₂ ∪ C) :=
          hx.imp id (fun h => theta'.symm.inner_subset₁ h)
        have hc := he₁.2 hex
        have hvOff : x ∉ V := hx.elim (fun h => disjoint_left.1 hVoff h)
          (fun h => (he₂.2 (Or.inr h)).2)
        have hiOff : x ∉ Surface.inner I := fun hi => hx.elim
          (fun h => disjoint_left.1 theta.disjoint_inner h (theta'.inner_subset₁ hi))
          (fun h => disjoint_left.1 theta'.disjoint_inner hi h)
        refine ⟨hc.1, ?_⟩
        rintro (((hi | hi) | hp) | hq)
        · exact hiOff hi
        · rcases he₃.2 hi with hu | hv
          · exact hc.2 (Or.inl (Or.inr hu))
          · exact hvOff hv
        · exact hc.2 (Or.inl (Or.inl hp))
        · exact hc.2 (Or.inr hq)

  have hLineF : IsLineWithEnds (range f) a b := by simpa only [hf₀, hf₁] using hf.isLineWithEnds
  have hLineG : IsLineWithEnds (range g) a b := by simpa only [hg₀, hg₁] using hg.isLineWithEnds
  rcases hside with h | h
  · exact finish theta.symm hJ₂ hJ₁ hLineG hLineF h
  · exact finish theta hJ₁ hJ₂ hLineF hLineG h

/-- The two complementary Jordan domains of a pair of proper rungs. -/
theorem annular_sectors {F I P Q : Set ℂ} {a b s t : ℂ}
    (hF : IsOArc F) (hI : IsOArc I) (ha : a ∈ F) (hb : b ∈ F)
    (hP : IsLineWithEnds P a s) (hQ : IsLineWithEnds Q b t)
    (hs : s ∈ I) (ht : t ∈ I) (hIin : closedInner I ⊆ inner F)
    (hPI : P ∩ I = {s}) (hQI : Q ∩ I = {t}) (hPQ : Disjoint P Q)
    (hPF : P \ {a} ⊆ inner F) (hQF : Q \ {b} ⊆ inner F) :
    ∃ J₁ J₂ : Set ℂ, IsOArc J₁ ∧ IsOArc J₂ ∧
      J₁ ⊆ F ∪ I ∪ P ∪ Q ∧ J₂ ⊆ F ∪ I ∪ P ∪ Q ∧
      Disjoint (inner J₁) (inner J₂) ∧
      inner F \ (closedInner I ∪ P ∪ Q) = inner J₁ ∪ inner J₂ := by
  obtain ⟨K⟩ := exists_annular_sector_partition hF hI ha hb hP hQ hs ht hIin hPI hQI hPQ hPF hQF
  exact ⟨K.boundary false, K.boundary true, K.boundary_jordan false, K.boundary_jordan true,
    K.boundary_subset false, K.boundary_subset true, K.inside_disjoint, K.inside_cover⟩

end Paper2.ExtGST
