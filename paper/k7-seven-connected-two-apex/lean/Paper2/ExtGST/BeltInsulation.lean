module

public import Paper2.ExtGST.BandNests
public import Paper2.ExtGST.SphereDrawing
public import Paper2.ExtGST.Insulation
public import GraphMinor.GM09.RuralAdd
public import GraphMinor.GM11.GlueDiscs

@[expose] public section

namespace Paper2.ExtGST

open Set SimpleGraph GraphMinor Surface HighTangle

variable {V : Type} {G : SimpleGraph V} {p q : ℕ}

/-- The rings strictly outside the belt together with all rails
supply the boundaries of the insulation discs. -/
def persistentCompass (A : RailedAnnulus G p q) : G.Subgraph :=
  (⨆ i : {i : Fin p // i.val < p / 2 - 2 ∨ p / 2 + 2 < i.val}, (A.ring i.val).toSubgraph) ⊔
    ⨆ r, (A.rail r).toSubgraph

theorem persistentCompass_le (A : RailedAnnulus G p q) : persistentCompass A ≤ A.compass :=
  sup_le (iSup_le fun i => A.ring_embedded i.val) (iSup_le A.rail_embedded)

/-- The middle belt enlarged by one ring on each side. -/
def paddedBelt (A : RailedAnnulus G p q) (hp : 9 ≤ p) : Set ℂ :=
  closedInner (A.drawing.cycleImage (A.ring ⟨p / 2 - 3, by omega⟩).support.dropLast) \
    Surface.inner (A.drawing.cycleImage (A.ring ⟨p / 2 + 3, by omega⟩).support.dropLast)

private theorem attachment_rims_of_band {h : ℕ} (hh : 0 < h)
    (A : RailedAnnulus G p q) (hp : 2 * h + 13 ≤ p) (hq : 8 * h + 6 ≤ q)
    {x : ℂ} (hx : x ∈ paddedBelt A (by omega)) :
    ∃ C : Fin h → Set ℂ,
      (∀ i, IsOArc (C i) ∧ C i ⊆ A.image (persistentCompass A)) ∧
      (∀ i j, i < j → closedInner (C j) ⊆ Surface.inner (C i)) ∧
      x ∈ Surface.inner (C ⟨h - 1, by omega⟩) ∧
      Disjoint (closedInner (C ⟨0, hh⟩))
        (A.drawing.cycleImage (A.ring ⟨0, by omega⟩).support.dropLast ∪
          A.drawing.cycleImage (A.ring ⟨p - 1, by omega⟩).support.dropLast) := by
  classical
  let R (i : Fin p) := A.drawing.cycleImage (A.ring i).support.dropLast
  let L (r : Fin q) := A.image (A.rail r).toSubgraph
  let u : Fin p := ⟨p / 2 - (h + 4), by omega⟩
  let v : Fin p := ⟨p / 2 + (h + 4), by omega⟩
  let a (i : Fin h) : Fin p := ⟨p / 2 - (h + 3) + i.val, by omega⟩
  let b (i : Fin h) : Fin p := ⟨p / 2 + (h + 3) - i.val, by omega⟩
  let m : Fin p := ⟨0, by omega⟩
  let n : Fin p := ⟨p - 1, by omega⟩
  let m₅ : Fin p := ⟨p / 2 - 3, by omega⟩
  let n₅ : Fin p := ⟨p / 2 + 3, by omega⟩
  have hu : 0 < u.val := by dsimp [u]; omega
  have hv : v.val + 1 < p := by dsimp [v]; omega
  have huv : u < v := by change u.val < v.val; dsimp [u, v]; omega
  let B₀ : RungBand L (R u) (R v) := Classical.choice (exists_rungBand A u v hu huv hv)
  have ha (i : Fin h) : 0 < (a i).val := by dsimp [a]; omega
  have hb (i : Fin h) : (b i).val + 1 < p := by dsimp [b]; omega
  have hab (i : Fin h) : a i < b i := by change (a i).val < (b i).val; dsimp [a, b]; omega
  let B (i : Fin h) : RungBand L (R (a i)) (R (b i)) :=
    Classical.choice (exists_rungBand A (a i) (b i) (ha i) (hab i) (hb i))
  have hua (i : Fin h) : u < a i := by change u.val < (a i).val; dsimp [u, a]; omega
  have hbv (i : Fin h) : b i < v := by change (b i).val < v.val; dsimp [b, v]; omega
  have has (i j : Fin h) (hij : i < j) : a i < a j := by
    change (a i).val < (a j).val
    change i.val < j.val at hij
    dsimp [a]
    omega
  have hbs (i j : Fin h) (hij : i < j) : b j < b i := by
    change (b j).val < (b i).val
    change i.val < j.val at hij
    dsimp [b]
    omega
  have hAm (i : Fin h) : a i < m₅ := by change (a i).val < m₅.val; dsimp [a, m₅]; omega
  have hBn (i : Fin h) : n₅ < b i := by change n₅.val < (b i).val; dsimp [b, n₅]; omega
  let last : Fin h := ⟨h - 1, by omega⟩
  have hx' : x ∈ Surface.inner (R (a last)) \ closedInner (R (b last)) :=
    ⟨A.nested (a last) m₅ (hAm last) hx.1,
      fun hi => hx.2 (A.nested n₅ (b last) (hBn last) hi)⟩
  obtain ⟨C, hC, hNest, hxC⟩ := nests_in_rungBands hh (by simpa using hq) B₀ B
    (fun i => A.nested u (a i) (hua i)) (fun i => A.nested (b i) v (hbv i))
    (fun i j hij => A.nested (a i) (a j) (has i j hij))
    (fun i j hij => A.nested (b j) (b i) (hbs i j hij)) hx'
  have hRing (i : Fin p) (hi : i.val < p / 2 - 2 ∨ p / 2 + 2 < i.val) :
      R i ⊆ A.image (persistentCompass A) := by
    dsimp only [R]
    rw [← ring_image_eq_cycleImage]
    exact image_mono A ((le_iSup (fun j : {j : Fin p //
      j.val < p / 2 - 2 ∨ p / 2 + 2 < j.val} => (A.ring j.val).toSubgraph)
        ⟨i, hi⟩).trans le_sup_left)
  have hRail : (⋃ r, L r) ⊆ A.image (persistentCompass A) :=
    iUnion_subset fun r => image_mono A ((le_iSup (fun j => (A.rail j).toSubgraph) r).trans le_sup_right)
  refine ⟨C, ?_, hNest, hxC, ?_⟩
  · intro i
    have ha' : (a i).val < p / 2 - 2 := by
      have hi : (a i).val < m₅.val := hAm i
      dsimp only [m₅] at hi
      omega
    have hb' : p / 2 + 2 < (b i).val := by
      have hi : n₅.val < (b i).val := hBn i
      dsimp only [n₅] at hi
      omega
    exact ⟨(hC i).1, (hC i).2.1.trans
      (union_subset (union_subset (hRing (a i) (Or.inl ha')) (hRing (b i) (Or.inr hb'))) hRail)⟩
  let first : Fin h := ⟨0, hh⟩
  have hOut : m < a first := ha first
  have hIn : b first < n := by change (b first).val < p - 1; have := hb first; omega
  refine disjoint_left.2 fun y hy hr => ?_
  have hy' := (hC first).2.2 hy
  rcases hr with h | h
  · exact (A.nested m (a first) hOut hy'.1).1 h
  · exact hy'.2 (A.nested (b first) n hIn (Or.inr h))

/-- Every point of the padded belt is insulated by the same fixed
subdrawing, independently of deletions in the middle belt. -/
theorem paddedBelt_isInsulated {h : ℕ} (hh : 0 < h) (A : RailedAnnulus G p q)
    (hp : 2 * h + 13 ≤ p) (hq : 8 * h + 6 ≤ q)
    {B : Drawing (OnePoint EuclideanPlane)} {Y : Set (OnePoint EuclideanPlane)}
    (hB : sph '' A.image (persistentCompass A) ⊆ B.U)
    (hY : Y ⊆ sph '' (A.drawing.cycleImage (A.ring ⟨0, by omega⟩).support.dropLast ∪
        A.drawing.cycleImage (A.ring ⟨p - 1, by omega⟩).support.dropLast))
    {x : ℂ} (hx : x ∈ paddedBelt A (by omega)) : GM22.IsInsulated B Y h (sph x) := by
  obtain ⟨C, hC, hNest, hxC, hd⟩ := attachment_rims_of_band hh A hp hq hx
  let Δ (i : Fin h) := sph '' closedInner (C i)
  have hBd (i : Fin h) : IsClosedDisc (Δ i) ∧ discBd (Δ i) = sph '' C i := by
    obtain ⟨hD, hE⟩ := isClosedDisc_closedInner (hC i).1
    obtain ⟨hD', hE'⟩ := GM11.isClosedDisc_image hD isOpenEmbedding_sph.continuous.continuousOn
      isOpenEmbedding_sph.injective.injOn
    exact ⟨hD', hE'.trans (congrArg (sph '' ·) hE)⟩
  have hEq (i : Fin h) : Surface.subBd (Δ i) = discBd (Δ i) :=
    (GM11.subBd_eq_frontier _).trans (GM11.IsClosedDisc.frontier_eq_discBd GM09.isClosedSurface_sphere
      (hBd i).1)
  have hInt (i : Fin h) : Δ i \ Surface.subBd (Δ i) = sph '' Surface.inner (C i) := by
    rw [hEq, (hBd i).2]
    change sph '' closedInner (C i) \ sph '' C i = _
    rw [← image_sdiff isOpenEmbedding_sph.injective, closedInner_sdiff (hC i).1]
  refine ⟨Δ, fun i => ⟨(hBd i).1, hEq i, ?_⟩, ?_, ?_⟩
  · rw [hEq, (hBd i).2]
    exact (Set.image_mono (hC i).2).trans hB
  · intro i hi
    rw [hInt]
    exact Set.image_mono (hNest i ⟨i.val + 1, hi⟩ (Nat.lt_succ_self _))
  · intro hh'
    rw [hInt]
    refine ⟨mem_image_of_mem sph hxC, disjoint_left.2 ?_⟩
    rintro y hy ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hb'⟩ := hY hy
    exact disjoint_left.1 hd ha (isOpenEmbedding_sph.injective hb' ▸ hb)

end Paper2.ExtGST
