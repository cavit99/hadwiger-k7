/-
Adapted from Dunpeng Cai's FourColorStudy (Apache-2.0),
revision aef0979891997ebd3be6a6b8de81eba5ae83a4e5.
See LICENSE and NOTICE in this directory.
-/
module

public import Paper2.Basic
public import Paper2.ExtBridges.FourColor.Regions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Path
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum

/-! # Vertex sites from a plane drawing

Each closed site consists of the vertex and the first closed half of every
incident arc directed away from it. The core uses the same halves with the
midpoints removed.
-/

set_option warningAsError true

public section

namespace Paper2.ExtBridges.FourColor

open Set unitInterval

universe u

/-- A drawing by simple arcs in the real plane with its product topology. An arc is
specified for each orientation of an edge, with reverse parametrization in the opposite direction.
The image of an edge meets the vertex set only at its endpoints, and distinct edges can
meet only at common endpoints. -/
structure PlaneDrawing {V : Type u} (G : SimpleGraph V) where
  vertex : V ↪ (ℝ × ℝ)
  arc : ∀ {u v}, G.Adj u v → Path (vertex u) (vertex v)
  arc_injective : ∀ {u v} (h : G.Adj u v), Function.Injective (arc h)
  reverse_arc : ∀ {u v} (h : G.Adj u v), arc h.symm = (arc h).symm
  vertex_on_arc : ∀ {u v w} (h : G.Adj u v),
    vertex w ∈ Set.range (arc h) → w = u ∨ w = v
  intersection : ∀ {u v x y} (h : G.Adj u v) (k : G.Adj x y),
    ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) →
      Set.range (arc h) ∩ Set.range (arc k) ⊆ {vertex u, vertex v} ∩ {vertex x, vertex y}

namespace PlaneDrawing

noncomputable section

variable {V : Type u} {G : SimpleGraph V} (D : PlaneDrawing G)

private def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

private theorem zero_lt_half : (0 : I) < half := by
  change (0 : ℝ) < 1 / 2
  norm_num

private theorem half_lt_one : half < (1 : I) := by
  change (1 : ℝ) / 2 < 1
  norm_num

private theorem symm_half : σ half = half := by
  apply Subtype.ext
  change 1 - (1 / 2 : ℝ) = 1 / 2
  norm_num

private def star (T : Set I) (v : V) : Set (ℝ × ℝ) :=
  {D.vertex v} ∪ ⋃ w : {w // G.Adj v w}, D.arc w.property '' T

private theorem mem_star {T : Set I} {v : V} {p : ℝ × ℝ} :
    p ∈ D.star T v ↔ p = D.vertex v ∨
      ∃ (w : V) (h : G.Adj v w) (t : I), t ∈ T ∧ D.arc h t = p := by
  simp only [star, mem_union, mem_singleton_iff, mem_iUnion, mem_image, Subtype.exists]

private theorem core_preconnected (v : V) : IsPreconnected (D.star (Iio half) v) := by
  apply isPreconnected_of_forall (D.vertex v)
  intro p hp
  rcases D.mem_star.mp hp with rfl | ⟨w, h, t, ht, heq⟩
  · refine ⟨{D.vertex v}, subset_union_left, rfl, rfl, isPreconnected_singleton⟩
  · refine ⟨D.arc h '' Iio half, ?_, ⟨0, zero_lt_half, (D.arc h).source⟩,
      ⟨t, ht, heq⟩, isPreconnected_Iio.image _ (D.arc h).continuous.continuousOn⟩
    intro q hq
    exact Or.inr (mem_iUnion.mpr ⟨⟨w, h⟩, hq⟩)

private theorem arc_eq_start_of_vertex {v w z : V} (h : G.Adj v w) {t : I}
    (ht : t ≤ half) (hz : D.arc h t = D.vertex z) : z = v := by
  rcases D.vertex_on_arc h ⟨t, hz⟩ with hzv | hzw
  · exact hzv
  · subst z
    have ht1 := D.arc_injective h (hz.trans (D.arc h).target.symm)
    exact False.elim ((ht.trans_lt half_lt_one).ne ht1)

private theorem vertex_not_in_other_site {v w : V} (hvw : v ≠ w) :
    D.vertex v ∉ D.star (Iic half) w := by
  intro hm
  rcases D.mem_star.mp hm with heq | ⟨z, h, t, ht, heq⟩
  · exact hvw (D.vertex.injective heq)
  · exact hvw (D.arc_eq_start_of_vertex h ht heq)

private theorem core_avoids_other_site {v w : V} (hvw : v ≠ w) :
    Disjoint (D.star (Iio half) v) (D.star (Iic half) w) := by
  apply disjoint_left.mpr
  intro p hp hq
  rcases D.mem_star.mp hp with rfl | ⟨a, h, t, ht, htp⟩
  · exact D.vertex_not_in_other_site hvw hq
  rcases D.mem_star.mp hq with heq | ⟨b, k, s, hs, hsp⟩
  · exact hvw ((D.arc_eq_start_of_vertex h (le_of_lt ht) (htp.trans heq)).symm)
  by_cases rev : v = b ∧ a = w
  · obtain ⟨rfl, rfl⟩ := rev
    rw [D.reverse_arc h] at hsp
    have hts : t = σ s := D.arc_injective h (htp.trans hsp.symm)
    have hslow : half ≤ σ s := by
      rw [← symm_half]
      exact unitInterval.symm_le_symm.mpr hs
    exact (not_lt_of_ge hslow) (hts ▸ ht)
  · have hd := D.intersection h k (fun hsame => hsame.elim (fun h' => hvw h'.1) rev)
      ⟨⟨t, htp⟩, ⟨s, hsp⟩⟩
    have eqv : p = D.vertex v := by
      rcases mem_insert_iff.mp hd.1 with heq | heq
      · exact heq
      · have h' := D.arc_eq_start_of_vertex h (le_of_lt ht)
          (htp.trans (mem_singleton_iff.mp heq))
        exact False.elim (h.ne h'.symm)
    have eqw : p = D.vertex w := by
      rcases mem_insert_iff.mp hd.2 with heq | heq
      · exact heq
      · have h' := D.arc_eq_start_of_vertex k hs (hsp.trans (mem_singleton_iff.mp heq))
        exact False.elim (k.ne h'.symm)
    exact hvw (D.vertex.injective (eqv.symm.trans eqw))

private theorem midpoint_mem_closure {v w : V} (h : G.Adj v w) :
    D.arc h half ∈ closure (D.star (Iio half) v) := by
  apply closure_mono (show D.arc h '' Iio half ⊆ D.star (Iio half) v from
    fun p hp => Or.inr (mem_iUnion.mpr ⟨⟨w, h⟩, hp⟩))
  apply image_closure_subset_closure_image (D.arc h).continuous
  refine ⟨half, ?_, rfl⟩
  rw [closure_Iio' (a := half) ⟨(0 : I), zero_lt_half⟩]
  exact mem_Iic.mpr (le_refl half)

private theorem midpoint_not_in_other_site {v w z : V} (h : G.Adj v w)
    (hzv : z ≠ v) (hzw : z ≠ w) : D.arc h half ∉ D.star (Iic half) z := by
  intro hm
  rcases D.mem_star.mp hm with heq | ⟨a, k, s, _, hsp⟩
  · exact hzv (D.arc_eq_start_of_vertex h le_rfl heq)
  · have hne : ¬ ((v = z ∧ w = a) ∨ (v = a ∧ w = z)) :=
      fun heq => heq.elim (fun h' => hzv h'.1.symm) (fun h' => hzw h'.2.symm)
    have hd := D.intersection h k hne ⟨⟨half, rfl⟩, ⟨s, hsp⟩⟩
    rcases mem_insert_iff.mp hd.1 with heq | heq
    · exact (ne_of_gt zero_lt_half)
        (D.arc_injective h (heq.trans (D.arc h).source.symm))
    · exact h.ne (D.arc_eq_start_of_vertex h le_rfl (mem_singleton_iff.mp heq)).symm

/-- Every plane drawing of a finite graph supplies closed sites with connected
private cores and the contact points required by the region construction. -/
def toClosedSiteModel [Finite V] : ClosedSiteModel G where
  vertex := D.vertex
  site := D.star (Iic half)
  core := D.star (Iio half)
  site_closed v := by
    have hcompact : IsCompact (Iic half) := by
      rw [← Icc_bot]
      exact isCompact_Icc
    exact isClosed_singleton.union (isClosed_iUnion_of_finite fun w =>
      (hcompact.image (D.arc w.property).continuous).isClosed)
  core_preconnected := D.core_preconnected
  vertex_mem_core _ := Or.inl rfl
  core_subset_site v := by
    exact union_subset_union_right _ (iUnion_mono fun _ => image_mono Iio_subset_Iic_self)
  core_avoids_site := D.core_avoids_other_site
  edge_contact := by
    intro v w h
    refine ⟨D.arc h half, D.midpoint_mem_closure h, ?_,
      fun z hzv hzw => D.midpoint_not_in_other_site h hzv hzw⟩
    have hw := D.midpoint_mem_closure h.symm
    rw [D.reverse_arc h] at hw
    change D.arc h (σ half) ∈ closure (D.star (Iio half) w) at hw
    simpa only [symm_half] using hw

end

end PlaneDrawing

open GraphMinor.HP25

private noncomputable def coordinates : ℂ ≃ₜ (ℝ × ℝ) :=
  Complex.equivRealProdCLM.toHomeomorph

private theorem exists_arc {V : Type u} {G : SimpleGraph V}
    (φ : PlaneEmbedding G Set.univ) {u v : V} (h : G.Adj u v) :
    ∃ p : Path (coordinates (φ.pt u)) (coordinates (φ.pt v)),
      Function.Injective p ∧ range p = coordinates '' φ.line u v := by
  obtain ⟨f, h0, h1⟩ := φ.isLine u (mem_univ _) v (mem_univ _) h
  let p : Path (coordinates (φ.pt u)) (coordinates (φ.pt v)) :=
    ⟨⟨fun t => coordinates (f t).val,
      coordinates.continuous.comp (continuous_subtype_val.comp f.continuous)⟩,
      congrArg coordinates h0, congrArg coordinates h1⟩
  refine ⟨p, fun _ _ he => f.injective (Subtype.ext (coordinates.injective he)), ?_⟩
  ext q
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨(f t).val, (f t).property, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨f.symm ⟨z, hz⟩, ?_⟩
    change coordinates (f (f.symm ⟨z, hz⟩)).val = coordinates z
    rw [f.apply_symm_apply]

/-- Parametrise one orientation of each edge line and reverse that path for the other. -/
noncomputable def drawingOfEmbedding {V : Type u} [Finite V] {G : SimpleGraph V}
    (φ : PlaneEmbedding G Set.univ) : PlaneDrawing G := by
  classical
  letI := Fintype.ofFinite V
  let rank := Fintype.equivFin V
  let arc {u v : V} (h : G.Adj u v) :=
    if rank u < rank v then (exists_arc φ h).choose else (exists_arc φ h.symm).choose.symm
  have arc_range {u v : V} (h : G.Adj u v) : range (arc h) = coordinates '' φ.line u v := by
    by_cases huv : rank u < rank v
    · rw [show arc h = (exists_arc φ h).choose by simp [arc, huv]]
      exact (exists_arc φ h).choose_spec.2
    · rw [show arc h = (exists_arc φ h.symm).choose.symm by simp [arc, huv],
        Path.symm_range, (exists_arc φ h.symm).choose_spec.2, φ.line_comm v u]
  refine
    { vertex := ⟨fun v => coordinates (φ.pt v),
        fun _ _ he => φ.injOn (mem_univ _) (mem_univ _) (coordinates.injective he)⟩
      arc := @arc
      arc_injective := ?_
      reverse_arc := ?_
      vertex_on_arc := ?_
      intersection := ?_ }
  · intro u v h
    by_cases huv : rank u < rank v
    · simpa only [arc, ite_eq_left huv] using (exists_arc φ h).choose_spec.1
    · rw [show arc h = (exists_arc φ h.symm).choose.symm by simp [arc, huv]]
      intro s t he
      apply unitInterval.symm_involutive.injective
      apply (exists_arc φ h.symm).choose_spec.1
      simpa only [Path.symm_apply, Function.comp_apply] using he
  · intro u v h
    rcases lt_or_gt_of_ne (fun he => h.ne (rank.injective he)) with huv | hvu
    · simp only [arc, ite_eq_left huv, ite_eq_right huv.not_gt]
    · simp only [arc, ite_eq_left hvu, ite_eq_right hvu.not_gt, Path.symm_symm]
  · intro u v w h hw
    rw [arc_range h] at hw
    obtain ⟨z, hz, he⟩ := hw
    exact φ.avoid u (mem_univ _) v (mem_univ _) h w (mem_univ _)
      (coordinates.injective he ▸ hz)
  · intro u v x y h k hne
    rw [arc_range h, arc_range k]
    rintro q ⟨⟨z, hz, rfl⟩, ⟨w, hw, he⟩⟩
    have hw' : z ∈ φ.line x y := coordinates.injective he ▸ hw
    obtain ⟨a, ha, rfl⟩ := φ.inter u (mem_univ _) v (mem_univ _) x (mem_univ _) y (mem_univ _)
      h k (fun he' => hne (Sym2.eq_iff.mp he')) ⟨hz, hw'⟩
    have map_mem_pair {a b c : V} (hc : c ∈ ({a, b} : Set V)) :
        coordinates (φ.pt c) ∈ ({coordinates (φ.pt a), coordinates (φ.pt b)} : Set (ℝ × ℝ)) := by
      simp only [mem_insert_iff, mem_singleton_iff] at hc ⊢
      exact hc.imp (congrArg (coordinates ∘ φ.pt)) (congrArg (coordinates ∘ φ.pt))
    exact ⟨map_mem_pair ha.1, map_mem_pair ha.2⟩

end Paper2.ExtBridges.FourColor
