module

public import Paper2.Surfaces.KleinCircleCut
import Paper2.Surfaces.ArcDrawing
import GraphMinor.GM11.Regions

/-! Cutting the two mixed corners separates the two blocks of edges in
the angular circle of a conforming split. -/

public section

namespace Paper2.Surfaces.KleinSplitChart

open GraphMinor Surface Set Topology

private noncomputable def halfway : unitInterval := ⟨1 / 2,by norm_num⟩

private theorem halfway_mem : halfway ∈ Ioo (0 : unitInterval) 1 := by
  change (0 : ℝ) < halfway.val ∧ halfway.val < 1
  constructor <;> norm_num [halfway]

private noncomputable def colouredParameters (c d b : Bool) : Set unitInterval :=
  if c = d then (if c = b then univ else ∅)
  else (if c = b then Iic halfway else Ici halfway)

private theorem isClosed_colouredParameters (c d b : Bool) :
    IsClosed (colouredParameters c d b) := by
  cases c <;> cases d <;> cases b <;>
    simp [colouredParameters,isClosed_Iic,isClosed_Ici]

private theorem colouredParameters_zero (c d b : Bool) :
    (0 : unitInterval) ∈ colouredParameters c d b ↔ c = b := by
  have h : ¬ halfway ≤ (0 : unitInterval) := not_le_of_gt halfway_mem.1
  cases c <;> cases d <;> cases b <;> simp [colouredParameters,h]

private theorem colouredParameters_one (c d b : Bool) :
    (1 : unitInterval) ∈ colouredParameters c d b ↔ d = b := by
  have h : ¬ (1 : unitInterval) ≤ halfway := not_le_of_gt halfway_mem.2
  have hle := halfway_mem.2.le
  cases c <;> cases d <;> cases b <;> simp [colouredParameters,h,hle]

private theorem colouredParameters_union (c d : Bool) :
    colouredParameters c d true ∪ colouredParameters c d false = univ := by
  cases c <;> cases d <;>
    simp [colouredParameters,union_comm]

private theorem colouredParameters_inter (c d : Bool) (t : unitInterval)
    (h₁ : t ∈ colouredParameters c d true) (h₂ : t ∈ colouredParameters c d false) :
    c ≠ d ∧ t = halfway := by
  cases c <;> cases d
  · simp [colouredParameters] at h₁
  · exact ⟨by decide,le_antisymm (show t ≤ halfway from by simpa [colouredParameters] using h₂)
      (show halfway ≤ t from by simpa [colouredParameters] using h₁)⟩
  · exact ⟨by decide,le_antisymm (show t ≤ halfway from by simpa [colouredParameters] using h₁)
      (show halfway ≤ t from by simpa [colouredParameters] using h₂)⟩
  · simp [colouredParameters] at h₂

/-- If exactly two angular gaps have different colours at their ends,
a cut in each such gap separates the two colours. The whole interior
of an unmixed gap stays on the same side as its ends. -/
theorem exists_cut_colour_blocks {I : Type} [Finite I]
    (e : I ↪ Circle) (next : I → I) (hne : ∀ i, i ≠ next i)
    (c : I → Bool) {m n : I} (hmn : m ≠ n)
    (hMixed : ∀ i, c i ≠ c (next i) ↔ i = m ∨ i = n)
    (hGap : Pairwise fun i j => Disjoint (circleOpenArc (e i) (e (next i)))
      (circleOpenArc (e j) (e (next j))))
    (hOff : ∀ i, Disjoint (circleOpenArc (e i) (e (next i))) (range e))
    (hCover : (range e)ᶜ ⊆ ⋃ i, circleOpenArc (e i) (e (next i))) :
    ∃ a b : Circle, a ≠ b ∧
      ((a ∈ circleOpenArc (e m) (e (next m)) ∧ b ∈ circleOpenArc (e n) (e (next n))) ∨
        (b ∈ circleOpenArc (e m) (e (next m)) ∧ a ∈ circleOpenArc (e n) (e (next n)))) ∧
      (∀ i, e i ∈ circleOpenArc a b ↔ c i = true) ∧
      (∀ i, e i ∈ circleOpenArc b a ↔ c i = false) ∧
      (∀ i, c i = c (next i) → circleOpenArc (e i) (e (next i)) ⊆
        if c i then circleOpenArc a b else circleOpenArc b a) := by
  classical
  have hBool : true ≠ false := by decide
  let arc (i : I) := Circle.path (e i) (e (next i))
  let G (i : I) := circleOpenArc (e i) (e (next i))
  let cut (i : I) := arc i halfway
  have hCut (i : I) : cut i ∈ G i := ⟨halfway,halfway_mem,rfl⟩
  have hCutNe : cut m ≠ cut n := fun h => Set.disjoint_left.mp (hGap hmn) (hCut m) (h ▸ hCut n)
  let K (b : Bool) := ⋃ i, arc i '' colouredParameters (c i) (c (next i)) b
  have hClosed (b : Bool) : IsClosed (K b) :=
    isClosed_iUnion_of_finite fun i =>
      ((isClosed_colouredParameters ..).isCompact.image (arc i).continuous).isClosed
  have hArcMem (i : I) (t : unitInterval) : arc i t ∈ K true ∪ K false := by
    have ht : t ∈ colouredParameters (c i) (c (next i)) true ∪
        colouredParameters (c i) (c (next i)) false := by rw [colouredParameters_union]; trivial
    exact ht.elim
      (fun ht => Or.inl (mem_iUnion.mpr ⟨i,t,ht,rfl⟩))
      (fun ht => Or.inr (mem_iUnion.mpr ⟨i,t,ht,rfl⟩))
  have hCoverK : (univ : Set Circle) ⊆ K true ∪ K false := by
    intro z _
    by_cases h : z ∈ range e
    · obtain ⟨i,rfl⟩ := h
      have h₀ : arc i 0 = e i := (arc i).source
      exact h₀ ▸ hArcMem i 0
    · obtain ⟨i,t,_,rfl⟩ := mem_iUnion.mp (hCover h)
      exact hArcMem i t
  have hColour (i : I) : e i ∈ K (c i) := by
    refine mem_iUnion.mpr ⟨i,0,(colouredParameters_zero ..).mpr rfl,?_⟩
    exact (arc i).source
  have hEdgeColour (i : I) (b : Bool) : e i ∈ K b → c i = b := by
    intro h
    obtain ⟨j,t,ht,he⟩ := mem_iUnion.mp h
    rcases ArcLayout.endpoint_or_interior t with rfl | rfl | hi
    · have he' : j = i := e.injective ((arc j).source.symm.trans he)
      exact he' ▸ (colouredParameters_zero ..).mp ht
    · have he' : next j = i := e.injective ((arc j).target.symm.trans he)
      exact he' ▸ (colouredParameters_one ..).mp ht
    · exact (Set.disjoint_left.mp (hOff j) (show e i ∈ G j from ⟨t,hi,he⟩)
        (mem_range_self i)).elim
  have hInter : K true ∩ K false ⊆ {cut m,cut n} := by
    rintro z ⟨hR,hL⟩
    have hno : z ∉ range e := by
      rintro ⟨i,rfl⟩
      exact hBool ((hEdgeColour i true hR).symm.trans (hEdgeColour i false hL))
    obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hR
    obtain ⟨j,u,hu,he⟩ := mem_iUnion.mp hL
    have hInterior (i : I) (t : unitInterval) (h : arc i t ∉ range e) : t ∈ Ioo 0 1 := by
      rcases ArcLayout.endpoint_or_interior t with rfl | rfl | ht
      · exact (h ((arc i).source.symm ▸ mem_range_self i)).elim
      · exact (h ((arc i).target.symm ▸ mem_range_self (next i))).elim
      · exact ht
    have hi : arc i t ∈ G i := ⟨t,hInterior i t hno,rfl⟩
    have hj : arc i t ∈ G j := ⟨u,hInterior j u (he.symm ▸ hno),he⟩
    have hji : j = i := by
      by_contra h
      exact Set.disjoint_left.mp (hGap h) hj hi
    subst j
    have hut := Circle.path_injective_of_ne (fun h => hne i (e.injective h)) he
    subst u
    obtain ⟨hmix,rfl⟩ := colouredParameters_inter _ _ _ ht hu
    rcases (hMixed i).mp hmix with rfl | rfl
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ rfl
  have hShores {S : Set Circle} (hS : IsPreconnected S) (hOff : Disjoint S {cut m,cut n}) :
      S ⊆ K true ∨ S ⊆ K false := by
    by_contra h
    rw [not_or] at h
    obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp h.1
    obtain ⟨b,hb,hb'⟩ := Set.not_subset.mp h.2
    obtain ⟨z,hz,hzt,hzf⟩ := isPreconnected_closed_iff.mp hS _ _ (hClosed true) (hClosed false)
      (subset_univ _ |>.trans hCoverK)
      ⟨b,hb,(hCoverK (mem_univ b)).resolve_right hb'⟩
      ⟨a,ha,(hCoverK (mem_univ a)).resolve_left ha'⟩
    exact Set.disjoint_left.mp hOff hz (hInter ⟨hzt,hzf⟩)
  let A := circleOpenArc (cut m) (cut n)
  let B := circleOpenArc (cut n) (cut m)
  have hPair : ({cut m,cut n} : Set Circle)ᶜ = A ∪ B :=
    compl_pair_eq_union_circleOpenArc hCutNe
  have hA := hShores (isPathConnected_circleOpenArc ..).isConnected.isPreconnected
    (disjoint_left.mpr (fun x hx hc => (hPair.symm.subset (Or.inl hx)) hc))
  have hB := hShores (isPathConnected_circleOpenArc ..).isConnected.isPreconnected
    (disjoint_left.mpr (fun x hx hc => (hPair.symm.subset (Or.inr hx)) hc))
  have hEdgesOff (i : I) : e i ∈ A ∪ B := by
    apply hPair.subset
    rintro (h | h)
    · exact Set.disjoint_left.mp (hOff m) (h.symm ▸ hCut m) (mem_range_self i)
    · exact Set.disjoint_left.mp (hOff n) (h.symm ▸ hCut n) (mem_range_self i)
  have hBoth (b : Bool) : ∃ i, c i ≠ b := by
    by_cases h : c m = b
    · exact ⟨next m,fun h' => (hMixed m).mpr (Or.inl rfl) (h.trans h'.symm)⟩
    · exact ⟨m,h⟩
  have hSep : (A ⊆ K true ∧ B ⊆ K false) ∨ (A ⊆ K false ∧ B ⊆ K true) := by
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · obtain ⟨j,hj⟩ := hBoth true
      exact (hj (hEdgeColour j true (union_subset hA hB (hEdgesOff j)))).elim
    · exact Or.inl ⟨hA,hB⟩
    · exact Or.inr ⟨hA,hB⟩
    · obtain ⟨j,hj⟩ := hBoth false
      exact (hj (hEdgeColour j false (union_subset hA hB (hEdgesOff j)))).elim
  have hEdgesComp (i : I) := hPair.symm.subset (hEdgesOff i)
  have hFinish {a b : Circle} (hPair : ({cut m,cut n} : Set Circle)ᶜ =
      circleOpenArc a b ∪ circleOpenArc b a) (hr : circleOpenArc a b ⊆ K true)
      (hl : circleOpenArc b a ⊆ K false) :
      (∀ i, e i ∈ circleOpenArc a b ↔ c i = true) ∧
      (∀ i, e i ∈ circleOpenArc b a ↔ c i = false) ∧
      ∀ i, c i = c (next i) → G i ⊆ if c i then circleOpenArc a b else circleOpenArc b a := by
    refine ⟨?_,?_,?_⟩
    · intro i
      refine ⟨fun h => hEdgeColour i _ (hr h),fun hc => ?_⟩
      have h := hPair.subset (hEdgesComp i)
      exact h.resolve_right fun h' => hBool (hc.symm.trans (hEdgeColour i _ (hl h')))
    · intro i
      refine ⟨fun h => hEdgeColour i _ (hl h),fun hc => ?_⟩
      have h := hPair.subset (hEdgesComp i)
      exact h.resolve_left fun h' => hBool.symm (hc.symm.trans (hEdgeColour i _ (hr h')))
    · intro i hc w hw
      have hmi : i ≠ m := fun h => (hMixed i).mpr (Or.inl h) hc
      have hni : i ≠ n := fun h => (hMixed i).mpr (Or.inr h) hc
      have hOff : w ∉ ({cut m,cut n} : Set Circle) := by
        rintro (rfl | rfl)
        · exact Set.disjoint_left.mp (hGap hmi) hw (hCut m)
        · exact Set.disjoint_left.mp (hGap hni) hw (hCut n)
      obtain ⟨t,ht,rfl⟩ := hw
      have hK : arc i t ∈ K (c i) := mem_iUnion.mpr
        ⟨i,t,by simp [colouredParameters,hc],rfl⟩
      have h := hPair.subset hOff
      cases hb : c i
      · simp only [Bool.false_eq_true,ite_false]
        exact h.resolve_left fun h' => hOff (hInter ⟨hr h',hb ▸ hK⟩)
      · simp only [ite_true]
        exact h.resolve_right fun h' => hOff (hInter ⟨hb ▸ hK,hl h'⟩)
  rcases hSep with ⟨hA,hB⟩ | ⟨hA,hB⟩
  · exact ⟨cut m,cut n,hCutNe,Or.inl ⟨hCut m,hCut n⟩,hFinish hPair hA hB⟩
  · exact ⟨cut n,cut m,hCutNe.symm,Or.inr ⟨hCut m,hCut n⟩,
      hFinish (hPair.trans (union_comm ..)) hB hA⟩

end Paper2.Surfaces.KleinSplitChart
