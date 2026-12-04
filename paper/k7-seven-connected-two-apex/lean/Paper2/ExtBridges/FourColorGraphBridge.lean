/-
Adapted from Dunpeng Cai's FourColorStudy (Apache-2.0),
revision aef0979891997ebd3be6a6b8de81eba5ae83a4e5.
See the licence and notice in FourColor/.
-/
import Paper2.ExtBridges.FourColor.Drawing
import FourColor.FourColorThm

/-! The finite graph form of the Four Colour Theorem for Paper 2's plane embeddings. -/

set_option warningAsError true

namespace FourColor.RealPlane

/-- The last step of Barish's `Solution.lean`. Both pinned packages provide a
module named `Solution`, so apply the compactness lemma here. -/
theorem four_color (m : Map) (h : SimpleMap m) : ColorableWith 4 m :=
  compactness_extension four_color_finite m h

end FourColor.RealPlane

namespace Paper2.ExtBridges.FourColor

open Set
open _root_.FourColor.RealPlane (Point Map SimpleMap Adjacent ColorableWith)

universe u

namespace PlaneRegionModel

private def coords (p : Point) : ℝ × ℝ := (p.x, p.y)

private def point (p : ℝ × ℝ) : Point := ⟨p.1, p.2⟩

private theorem isOpen_of_mapOpen {r : FourColor.RealPlane.Region}
    (hr : FourColor.RealPlane.Open r) : IsOpen {x | r (point x)} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨U, hxU, hU⟩ := hr (point x) hx
  let rect := Ioo U.hspan.lo U.hspan.hi ×ˢ Ioo U.vspan.lo U.vspan.hi
  exact ⟨rect, fun y hy => hU (point y) hy, isOpen_Ioo.prod isOpen_Ioo, hxU⟩

private theorem mapOpen_of_isOpen {s : Set (ℝ × ℝ)} (hs : IsOpen s) :
    FourColor.RealPlane.Open (fun p => coords p ∈ s) := by
  intro p hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs (coords p) hp
  refine ⟨⟨⟨p.x - r, p.x + r⟩, ⟨p.y - r, p.y + r⟩⟩, ?_, ?_⟩
  · change (p.x - r < p.x ∧ p.x < p.x + r) ∧ (p.y - r < p.y ∧ p.y < p.y + r)
    constructor <;> constructor <;> linarith
  · intro q hq
    apply hball
    change coords q ∈ Metric.ball (p.x, p.y) r
    rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo]
    exact hq

private theorem mapClosure_iff {s : Set (ℝ × ℝ)} {q : Point} :
    FourColor.RealPlane.closure (fun p => coords p ∈ s) q ↔ coords q ∈ closure s := by
  rw [mem_closure_iff]
  constructor
  · intro h U hU hq
    obtain ⟨p, hpS, hpU⟩ := h _ (mapOpen_of_isOpen hU) hq
    exact ⟨coords p, hpU, hpS⟩
  · intro h U hU hq
    obtain ⟨p, hpU, hpS⟩ := h _ (isOpen_of_mapOpen hU) hq
    exact ⟨point p, hpS, hpU⟩

private theorem mapConnected_of_preconnected {s : Set (ℝ × ℝ)} (hs : IsPreconnected s) :
    FourColor.RealPlane.Connected (fun p => coords p ∈ s) := by
  intro U W hU hW hcover hUs hWs
  have hsub : s ⊆ {x | U (point x)} ∪ {x | W (point x)} :=
    fun x hx => hcover (point x) hx
  obtain ⟨p, hpU, hpS⟩ := hUs
  obtain ⟨q, hqW, hqS⟩ := hWs
  obtain ⟨x, _, hxU, hxW⟩ := hs _ _ (isOpen_of_mapOpen hU) (isOpen_of_mapOpen hW)
    hsub ⟨coords p, hpS, hpU⟩ ⟨coords q, hqS, hqW⟩
  exact ⟨point x, hxU, hxW⟩

variable {V : Type u} {G : SimpleGraph V} (M : PlaneRegionModel G)

/-- Two points are equivalent exactly when they lie in one common vertex region. -/
private def toMap : Map :=
  fun p q => ∃ v, coords p ∈ M.region v ∧ coords q ∈ M.region v

private theorem unique_region {u v : V} {p : ℝ × ℝ}
    (hu : p ∈ M.region u) (hv : p ∈ M.region v) : u = v := by
  by_contra h
  exact Set.disjoint_left.mp (M.disjoint_region h) hu hv

private theorem map_region_eq {v : V} {p : Point} (hp : coords p ∈ M.region v) :
    M.toMap p = (fun q => coords q ∈ M.region v) := by
  funext q
  apply propext
  constructor
  · rintro ⟨w, hpw, hqw⟩
    rwa [M.unique_region hpw hp] at hqw
  · intro hq
    exact ⟨v, hp, hq⟩

/-- The relation induced by the vertex regions defines a simple map. -/
private theorem simpleMap : SimpleMap M.toMap where
  map_sym := by
    rintro p q ⟨w, hp, hq⟩
    exact ⟨w, hq, hp⟩
  map_trans := by
    rintro p q ⟨v, hp, hq⟩ r ⟨w, hqw, hrw⟩
    exact ⟨v, hp, M.unique_region hqw hq ▸ hrw⟩
  simple_map_open := by
    intro p
    by_cases h : ∃ v, coords p ∈ M.region v
    · obtain ⟨v, hp⟩ := h
      rw [M.map_region_eq hp]
      exact mapOpen_of_isOpen (M.isOpen_region v)
    · rintro q ⟨v, hp, _⟩
      exact (h ⟨v, hp⟩).elim
  simple_map_connected := by
    intro p
    by_cases h : ∃ v, coords p ∈ M.region v
    · obtain ⟨v, hp⟩ := h
      rw [M.map_region_eq hp]
      exact mapConnected_of_preconnected (M.isPreconnected_region v)
    · rintro U W _ _ _ ⟨q, _, v, hp, _⟩ _
      exact (h ⟨v, hp⟩).elim

private theorem closure_map_region_iff {v : V} {p q : Point}
    (hp : coords p ∈ M.region v) :
    FourColor.RealPlane.closure (M.toMap p) q ↔ coords q ∈ closure (M.region v) := by
  rw [M.map_region_eq hp]
  exact mapClosure_iff

/-- Each graph edge yields an adjacency in the induced simple map. -/
private theorem adjacent_of_adj {u v : V} (h : G.Adj u v) :
    Adjacent M.toMap (point (M.vertex u)) (point (M.vertex v)) := by
  obtain ⟨x, hxu, hxv, hxother⟩ := M.contact h
  let a := point (M.vertex u)
  let b := point (M.vertex v)
  let z := point x
  have ha : coords a ∈ M.region u := M.mem_region u
  have hb : coords b ∈ M.region v := M.mem_region v
  have hzu := (M.closure_map_region_iff (q := z) ha).mpr hxu
  have hzv := (M.closure_map_region_iff (q := z) hb).mpr hxv
  change Adjacent M.toMap a b
  refine ⟨?_, z, ?_, hzu, hzv⟩
  · rintro ⟨w, haw, hbw⟩
    exact h.ne ((M.unique_region ha haw).trans (M.unique_region hbw hb))
  · let reps : ℕ → Point := fun i => if i = 0 then a else b
    refine ⟨reps, ?_⟩
    intro p hp
    have hpm : M.toMap p p := hp.1
    obtain ⟨w, hpw, _⟩ := hpm
    have hzw := (M.closure_map_region_iff (q := z) hpw).mp hp.2
    by_cases hwu : w = u
    · subst w
      refine ⟨0, by decide, ?_⟩
      change M.toMap (reps 0) p ∧
        FourColor.RealPlane.closure (M.toMap (reps 0)) z
      simpa only [reps, ite_eq_left rfl] using And.intro (show M.toMap a p from ⟨u, ha, hpw⟩) hzu
    · by_cases hwv : w = v
      · subst w
        refine ⟨1, by decide, ?_⟩
        change M.toMap (reps 1) p ∧
          FourColor.RealPlane.closure (M.toMap (reps 1)) z
        simpa only [reps, ite_eq_right (by decide : (1 : ℕ) ≠ 0)] using
          And.intro (show M.toMap b p from ⟨v, hb, hpw⟩) hzv
      · exact (hxother w hwu hwv hzw).elim

/-- A four-colouring of the induced map pulls back to a proper vertex colouring. -/
private theorem colorable (M : PlaneRegionModel G) (h : ColorableWith 4 M.toMap) : G.Colorable 4 := by
  classical
  let p : V → Point := fun v => point (M.vertex v)
  obtain ⟨k, hk, reps, hcover⟩ := h
  have hmem (v : V) : FourColor.RealPlane.cover k (p v) :=
    hk.coloring_consistent (p v) (p v) ⟨v, M.mem_region v, M.mem_region v⟩
  choose color hcolor hrep using fun v => hcover (p v) (hmem v)
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨color v, hcolor v⟩) ?_⟩
  intro u v huv heq
  have hei : color u = color v := congrArg Fin.val heq
  have hkv : k (reps (color u)) (p v) := hei.symm ▸ hrep v
  exact hk.coloring_adjacent (M.adjacent_of_adj huv)
    (hk.map_trans (hk.map_sym (hrep u)) (p v) hkv)

end PlaneRegionModel

end Paper2.ExtBridges.FourColor

namespace Paper2

/-- Every finite graph with a plane embedding is four-colourable. -/
theorem fourColor_of_isPlanar {V : Type} [Finite V] (G : SimpleGraph V) (h : IsPlanar G) :
    G.Colorable 4 := by
  obtain ⟨φ⟩ := h
  let M := (ExtBridges.FourColor.drawingOfEmbedding φ).toClosedSiteModel.toPlaneRegionModel
  exact M.colorable (FourColor.RealPlane.four_color M.toMap M.simpleMap)

end Paper2
