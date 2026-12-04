module

public import Paper2.ExtKNTW18Nest.RingReplacement
import Paper2.ExtKNTW18Leaps.BandContacts
import Paper2.ExtKNTW18Nest.EarSchedule
import GraphMinor.GM07.CuffLayers
import GraphMinor.GM07.Section8
import GraphMinor.GM03.Section2a
import GraphMinor.GM19.Sides
import GraphMinor.GM16.ProperBridgeIntersections
import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type}

private theorem slit_in_path_connected_set {T : Type} [TopologicalSpace T] [T2Space T]
    (hS : IsClosedSurface T) {D E X : Set T} (hD : IsClosedDisc D) (hE : IsClosedDisc E)
    (hDE : Disjoint D E) (hX : IsPathConnected X) {p a : T}
    (hp : p ∈ X) (hpD : p ∈ D) (ha : a ∈ X) (haE : a ∈ E) :
    ∃ L ⊆ X, ∃ x y, IsLineWithEnds L x y ∧ x ∈ discBd D ∧ y ∈ discBd E ∧
      L ∩ D = {x} ∧ L ∩ E = {y} := by
  obtain ⟨γ, hγ⟩ := hX.joinedIn p hp a ha
  let Y := range γ
  have hY : Y ⊆ X := range_subset_iff.mpr hγ
  have hYc : IsClosed Y := (isCompact_range γ.continuous).isClosed
  have hpY : p ∈ Y := ⟨0, γ.source⟩
  have haY : a ∈ Y := ⟨1, γ.target⟩
  obtain ⟨L, x, y, hLY, hx, hy, hL, hLD, hLE⟩ :=
    GM07.exists_connecting_line_between_disjoint_closed
      (GM07.IsPathConnected.isArcConnected (isPathConnected_range γ.continuous))
      (inter_subset_left : Y ∩ D ⊆ Y) (inter_subset_left : Y ∩ E ⊆ Y)
      (hYc.inter hD.isClosed) (hYc.inter hE.isClosed)
      ⟨p, hpY, hpD⟩ ⟨a, haY, haE⟩ (hDE.mono inter_subset_right inter_subset_right)
  have heq (A : Set T) : L ∩ A = L ∩ (Y ∩ A) :=
    subset_antisymm (fun _ h => ⟨h.1, hLY h.1, h.2⟩) (fun _ h => ⟨h.1, h.2.2⟩)
  rw [← heq D] at hLD
  rw [← heq E] at hLE
  have hdense := GM11.closure_sdiff_pair hL
  have hbd {A : Set T} (hA : IsClosedDisc A) {z : T} (hzL : z ∈ L)
      (hz : z = x ∨ z = y) (hzA : z ∈ A) (he : L ∩ A = {z}) : z ∈ discBd A := by
    rw [← GM11.IsClosedDisc.frontier_eq_discBd hS hA, hA.isClosed.frontier_eq]
    refine ⟨hzA, fun hi => ?_⟩
    obtain ⟨w, hwA, hwL⟩ := mem_closure_iff.mp (hdense.symm ▸ hzL) _ isOpen_interior hi
    have hw : w = z := mem_singleton_iff.mp
      (he ▸ (show w ∈ L ∩ A from ⟨hwL.1, interior_subset hwA⟩))
    exact hwL.2 (hw ▸ hz)
  exact ⟨L, hLY.trans hY, x, y, hL,
    hbd hD hL.left_mem (Or.inl rfl) hx.2 hLD, hbd hE hL.right_mem (Or.inr rfl) hy.2 hLE, hLD, hLE⟩

/-- The slit of an annular drawing can avoid the drawing except for
its inner end if every circuit bounding the outer region and
separating the caps has a vertex on the inner cap. -/
theorem exists_annular_slit {T : Type} [TopologicalSpace T] [T2Space T]
    (hS : IsClosedSurface T) (hSphere : IsSphere T) (M : Drawing T)
    {D E : Set T} (hD : IsClosedDisc D) (hE : IsClosedDisc E) (hDE : Disjoint D E)
    (hDoff : Disjoint (discInt D) M.U) (hEoff : Disjoint (discInt E) M.U)
    (hfoot : ∀ p ∈ discInt D, ∀ a ∈ discInt E, ∀ (J : Drawing T) (F : Set T),
      J.IsCircuit → J.IsSubdrawing M →
      IsClosedDisc F → discBd F = J.U → a ∈ F → p ∉ F → (J.V ∩ discBd D).Nonempty) :
    ∃ L x y, IsLineWithEnds L x y ∧ x ∈ discBd D ∧ y ∈ discBd E ∧
      L ∩ D = {x} ∧ L ∩ E = {y} ∧ L ∩ M.U ⊆ M.V ∩ {x} := by
  have : ConnectedSpace T := (GM11.IsSphere.isClosedSurface hSphere).2
  have : LocallyConnectedSpace T := GM11.IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨p, hp⟩ := hD.nonempty_discInt
  obtain ⟨a, ha⟩ := hE.nonempty_discInt
  obtain ⟨P, hP, hpP⟩ := GM11.exists_region_of_notMem (Set.disjoint_left.mp hDoff hp)
  obtain ⟨A, hA, haA⟩ := GM11.exists_region_of_notMem (Set.disjoint_left.mp hEoff ha)
  by_cases he : P = A
  · rw [← he] at haA
    have hpath := GM11.isPathConnected_of_isOpen hS (GM11.region_isOpen hP)
      (GM11.region_isPreconnected hP) ⟨p, hpP⟩
    obtain ⟨L, hLP, x, y, hL, hx, hy, hLD, hLE⟩ :=
      slit_in_path_connected_set hS hD hE hDE hpath hpP (discInt_subset _ hp) haA (discInt_subset _ ha)
    exact ⟨L, x, y, hL, hx, hy, hLD, hLE,
      fun v hv => (GM11.region_subset hP (hLP hv.1) hv.2).elim⟩
  have hfar : P ∉ GM07.regLayer M A 0 := he
  obtain ⟨J, F, hJ, hJB, hF, hFbd, haF, hpF⟩ :=
    GM07.exists_layer_circuit hS hSphere hA hP haA hpP hfar
  have hJM : J.IsSubdrawing M := hJB.trans (Drawing.span_isSubdrawing M _ _)
  obtain ⟨v, hvJ, hvD⟩ := hfoot p hp a ha J F hJ hJM hF hFbd haF hpF
  have hvM : v ∈ M.V := hJM.1 hvJ
  have hvA : v ∈ closure A := by
    have h := GM07.boundary_subset_regions hS (hJB.U_subset (J.V_subset_U hvJ))
    simpa [GM07.regLayer] using h
  have hDP : discInt D ⊆ P := GM11.subset_region hP hD.isPreconnected_discInt hDoff hp hpP
  have hvP := closure_mono hDP (hD.subset_closure_discInt (discBd_subset _ hvD))
  have hpath : IsPathConnected (insert v P ∪ insert v A) :=
    (GM07.isPathConnected_insert_region_surface hS hP hvM hvP).union
      (GM07.isPathConnected_insert_region_surface hS hA hvM hvA) ⟨v, mem_insert _ _, mem_insert _ _⟩
  obtain ⟨L, hLX, x, y, hL, hx, hy, hLD, hLE⟩ :=
    slit_in_path_connected_set hS hD hE hDE hpath
      (Or.inl (mem_insert_of_mem _ hpP)) (discInt_subset _ hp)
      (Or.inr (mem_insert_of_mem _ haA)) (discInt_subset _ ha)
  refine ⟨L, x, y, hL, hx, hy, hLD, hLE, ?_⟩
  rintro z ⟨hzL, hzM⟩
  have hz : z = v := ((hLX hzL).elim
    (fun h => h.resolve_right (fun h => GM11.region_subset hP h hzM))
    (fun h => h.resolve_right (fun h => GM11.region_subset hA h hzM)))
  exact ⟨hz ▸ hvM, hLD ▸ ⟨hzL, hz ▸ discBd_subset _ hvD⟩⟩

private theorem annular_block_adjoint {p q : ℕ} {b : Fin (q + 1) → Fin (p + 1)}
    (hb : Monotone b) (hLast : b (Fin.last q) = Fin.last p) :
    ∃ f, GaloisConnection f b := by
  classical
  let I (i : Fin (p + 1)) := Finset.univ.filter fun j => i ≤ b j
  have hI (i : Fin (p + 1)) : (I i).Nonempty :=
    ⟨Fin.last q, by simp [I, hLast, Fin.le_last]⟩
  let f (i : Fin (p + 1)) := (I i).min' (hI i)
  refine ⟨f, fun i j => ⟨fun h => ?_, fun h => (I i).min'_le _ (by simpa [I] using h)⟩⟩
  exact (Finset.mem_filter.mp ((I i).min'_mem (hI i))).2.trans (hb h)

private theorem wrap_arc {q : ℕ} (hq : 0 < q) :
    arcSlots (Fin.last q) 0 = {Fin.last q, 0} ∧
      arcGaps (Fin.last q) 0 = {Fin.last q} := by
  have hn : ¬ Fin.last q ≤ (0 : Fin (q + 1)) := by
    simpa [Fin.le_def] using hq.ne'
  have hge (j : Fin (q + 1)) : Fin.last q ≤ j ↔ j = Fin.last q :=
    ⟨fun h => le_antisymm (Fin.le_last _) h, fun h => h ▸ le_rfl⟩
  have hle (j : Fin (q + 1)) : j ≤ 0 ↔ j = 0 :=
    ⟨fun h => le_antisymm h (Fin.zero_le _), fun h => h ▸ le_rfl⟩
  constructor <;> ext j
  · simp only [arcSlots, ite_eq_right hn, mem_union, mem_Ici, mem_Iic, mem_insert_iff, mem_singleton_iff,
      hge j, hle j]
  · simp only [arcGaps, ite_eq_right hn, mem_union, mem_Ici, mem_Iio, hge j, Fin.not_lt_zero,
      or_false, mem_singleton_iff]

/-- Glue the two copies of an old foot when the slit ends at that foot.
Only the wrap gap can acquire an additional traverser. The edge
certificate is read in the opened graph, with `none` the copy of the
foot at the last end of the old bank. -/
theorem identify_split_old_foot {q : ℕ} (hq : 0 < q) {B : Graph V E} (u : V)
    (a : BoundaryArcs (Option V) q) {X : Set (Option V)}
    (hX : ∀ v ∈ V(B), some v ∈ X) (hcopy : none ∈ X) (hu : u ∈ V(B))
    (hfirst : 0 ∈ a.slots (some u)) (hlast : Fin.last q ∈ a.slots none)
    (hcover : ∀ e ∈ E(B), ∃ i, ∀ v, B.Inc e v →
      ∃ x : Option V, x.getD u = v ∧ i ∈ a.slots x) :
    ∃ b : BoundaryArcs V q, b.CoversEdges B ∧
      (∀ x, a.slots x ⊆ b.slots (x.getD u)) ∧
      ∀ j, b.traversers V(B) j ⊆ (fun x : Option V => x.getD u) '' a.traversers X j ∪
        {v | v = u ∧ j = Fin.last q} := by
  classical
  obtain ⟨a₀, b₀, hs₀, hg₀⟩ := merge_arcs_at_common_slot
    (c := Fin.last q) (d := 0) (a := a.first (some u)) (b := a.last (some u))
    ⟨0, hfirst, (wrap_arc hq).1.symm ▸ mem_insert_of_mem _ (mem_singleton _)⟩
  obtain ⟨a₁, b₁, hs₁, hg₁⟩ := merge_arcs_at_common_slot
    (a := a₀) (b := b₀) (c := a.first none) (d := a.last none)
    ⟨Fin.last q, hs₀ (Or.inr ((wrap_arc hq).1.symm ▸ mem_insert _ _)), hlast⟩
  let b : BoundaryArcs V q :=
    ⟨fun v => if v = u then a₁ else a.first (some v), fun v => if v = u then b₁ else a.last (some v)⟩
  have hs (x : Option V) : a.slots x ⊆ b.slots (x.getD u) := by
    cases x with
    | none =>
      simpa only [BoundaryArcs.slots, b, Option.getD_none, ite_true] using
        (subset_union_right.trans hs₁ :
          arcSlots (a.first none) (a.last none) ⊆ arcSlots a₁ b₁)
    | some v =>
      by_cases hv : v = u
      · subst v
        simpa only [BoundaryArcs.slots, b, Option.getD_some, ite_true] using
          (subset_union_left.trans (hs₀.trans (subset_union_left.trans hs₁)) :
            arcSlots (a.first (some u)) (a.last (some u)) ⊆ arcSlots a₁ b₁)
      · simp only [BoundaryArcs.slots, b, Option.getD_some, hv, ite_false, Subset.rfl]
  refine ⟨b, ?_, hs, ?_⟩
  · intro e he
    obtain ⟨i, hi⟩ := hcover e he
    refine ⟨i, fun v hv => ?_⟩
    obtain ⟨x, rfl, hx⟩ := hi v hv
    exact hs x hx
  · intro j v hv
    by_cases hvu : v = u
    · subst v
      have hgap : j ∈ arcGaps a₁ b₁ := by
        simpa only [BoundaryArcs.gaps, b, ite_true] using hv.2
      rcases hg₁ hgap with h | h
      · rcases hg₀ h with h | h
        · exact Or.inl ⟨some u, ⟨hX u hu, h⟩, rfl⟩
        · exact Or.inr ⟨rfl, mem_singleton_iff.mp ((wrap_arc hq).2 ▸ h)⟩
      · exact Or.inl ⟨none, ⟨hcopy, h⟩, rfl⟩
    · refine Or.inl ⟨some v, ⟨hX v hv.1, ?_⟩, rfl⟩
      simpa only [BoundaryArcs.gaps, b, hvu, ite_false] using hv.2

/-- Close a band around the outer rim by adding the edge between the
last and first feet. The extra occurrence is charged to the wrap gap. -/
private theorem close_outer_bank {q : ℕ} (hq : 0 < q) (r : Fin (q + 1) → V)
    {B₀ B : Graph V E} (hB : B₀ ≤ B) (hV : V(B₀) = V(B))
    (hwrap : ∀ e ∈ E(B) \ E(B₀), ∀ v, B.Inc e v → v = r (Fin.last q) ∨ v = r 0)
    (a : BoundaryArcs V q) (ha : a.CoversEdges B₀) (har : ∀ j, j ∈ a.slots (r j)) :
    ∃ c : BoundaryArcs V q, c.CoversEdges B ∧ (∀ v, a.slots v ⊆ c.slots v) ∧
      ∀ j, c.traversers V(B) j ⊆ a.traversers V(B₀) j ∪
        {v | v = r (Fin.last q) ∧ j = Fin.last q} := by
  classical
  let u := r (Fin.last q)
  obtain ⟨p, z, hs, hg⟩ :=
    merge_arcs_at_common_slot (c := Fin.last q) (d := 0)
      ⟨Fin.last q, har _, (wrap_arc hq).1.symm ▸ mem_insert _ _⟩
  let c : BoundaryArcs V q :=
    ⟨fun v => if v = u then p else a.first v, fun v => if v = u then z else a.last v⟩
  have hslots (v : V) : a.slots v ⊆ c.slots v := by
    by_cases hv : v = u
    · subst v
      exact subset_union_left.trans (by simpa only [BoundaryArcs.slots, c, ite_true] using hs)
    · simp only [BoundaryArcs.slots, c, hv, ite_false, Subset.rfl]
  refine ⟨c, ?_, hslots, ?_⟩
  · intro e he
    by_cases he₀ : e ∈ E(B₀)
    · obtain ⟨j, hj⟩ := ha e he₀
      refine ⟨j, fun v hv => hslots v (hj v ?_)⟩
      obtain ⟨x, y, hxy⟩ := B₀.exists_isLink_of_mem_edgeSet he₀
      exact (isLink_iff_inc.mp (hxy.mono hB)).2.2 v hv |>.elim
        (fun h => h ▸ hxy.inc_left) (fun h => h ▸ hxy.inc_right)
    · refine ⟨0, fun v hv => ?_⟩
      rcases hwrap e ⟨he, he₀⟩ v hv with rfl | rfl
      · change 0 ∈ c.slots u
        simp only [BoundaryArcs.slots, c, ite_true]
        apply hs
        exact Or.inr ((wrap_arc hq).1.symm ▸ mem_insert_of_mem _ (mem_singleton _))
      · exact hslots _ (har 0)
  · intro j v hv
    by_cases hvu : v = u
    · subst v
      have hj : j ∈ arcGaps p z := by simpa only [BoundaryArcs.gaps, c, ite_true] using hv.2
      rcases hg hj with hj | hj
      · exact Or.inl ⟨hV.symm ▸ hv.1, hj⟩
      · exact Or.inr ⟨rfl, mem_singleton_iff.mp ((wrap_arc hq).2 ▸ hj)⟩
    · exact Or.inl ⟨hV.symm ▸ hv.1, by
        simpa only [BoundaryArcs.gaps, c, hvu, ite_false] using hv.2⟩

/-- Order the bridges of the opened annulus. The two banks have no
common feet, so the first and last ring feet participate in the same
ordering argument as the other ring feet. -/
theorem ordered_blocks_of_open_annulus {T : Society V E} (hT : T.IsRuralSociety)
    {p q : ℕ} (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (hs : Function.Injective s) (hr : Function.Injective r)
    (hbar : T.Ω.bar = range s ∪ range r) (hsep : Disjoint (range s) (range r))
    (hcross₁ : ∀ {i j x y}, i < j → y < x →
      Disjoint ({r i, s x} : Set V) {r j, s y} → T.Ω.Crosses (r i) (s x) (r j) (s y))
    (hcross₂ : ∀ {i x y z}, x < y → y < z →
      Disjoint ({s x, s z} : Set V) {r i, s y} → T.Ω.Crosses (s x) (s z) (r i) (s y))
    {H : Graph V E} (hH : H ≤ T.G) (hHV : V(H) = T.Ω.bar)
    (hHE : ∀ e ∈ E(H), ∃ i : Fin (q + 1), ∀ v, T.G.Inc e v →
      ∃ j, r j = v ∧ (j = i ∨ j.val + 1 = i.val))
    (hone : ∀ J, GM14.IsBridge T.G H J → (V(J) ∩ range r).Subsingleton) :
    ∃ (b : Fin (q + 1) → Fin (p + 1)) (home : V → Fin (q + 1)),
      Monotone b ∧ b (Fin.last q) = Fin.last p ∧
      ∀ e ∈ E(T.G), ∃ i : Fin (q + 1), ∀ v, T.G.Inc e v →
        (∃ j, s j = v ∧ j ≤ b i ∧ ∀ k < i, b k ≤ j) ∨
        (∃ j, r j = v ∧ (j = i ∨ j.val + 1 = i.val)) ∨
        (v ∉ range s ∧ v ∉ range r ∧ home v = i) := by
  classical
  let Pieces := {X : Set V // ∃ J, GM14.IsBridge T.G H J ∧ V(J) = X}
  let inside (J : Pieces) := J.val \ T.Ω.bar
  let feet (J : Pieces) := J.val ∩ T.Ω.bar
  have hinside : Pairwise fun J K : Pieces => Disjoint (inside J) (inside K) := by
    intro J K hJK
    refine Set.disjoint_left.mpr fun v hvJ hvK => ?_
    obtain ⟨J', hJ', hJV⟩ := J.property
    obtain ⟨K', hK', hKV⟩ := K.property
    have he := (GM16.isBridge_vertexSet_eq_of_inter hJ' hK').1 v
      ⟨hJV ▸ hvJ.1, hKV ▸ hvK.1⟩ (hHV ▸ hvJ.2)
    exact hJK (Subtype.ext (hJV.symm.trans (he.trans hKV)))
  obtain ⟨b, loc, hb, hbLast, hloc, hports⟩ :=
    planar_band_has_ordered_blocks hT s r hs
      (fun j i h => (Set.disjoint_left.mp hsep (mem_range_self j) (h.symm ▸ mem_range_self i)).elim)
      (inside := inside) (feet := feet)
      (fun _ => inter_subset_right) (fun _ => disjoint_sdiff_left) hinside (by
        intro J x y hx hy hxy
        obtain ⟨J', hJ', hJV⟩ := J.property
        obtain ⟨P, hP, hPV⟩ := path_in_bridge hJ'
          ⟨hJV ▸ hx.1, hHV ▸ hx.2⟩ ⟨hJV ▸ hy.1, hHV ▸ hy.2⟩ hxy
        exact ⟨P, hP.mono hJ'.2.1, by simpa only [inside, hHV, hJV] using hPV⟩)
      (by
        intro J i j hi hj
        obtain ⟨J', hJ', hJV⟩ := J.property
        exact hr (hone J' hJ' ⟨hJV ▸ hi.1, mem_range_self i⟩ ⟨hJV ▸ hj.1, mem_range_self j⟩))
      hr hcross₁ hcross₂
  have hinterior (v : V) (hv : v ∈ V(T.G) \ T.Ω.bar) : ∃ J : Pieces, v ∈ inside J := by
    obtain ⟨J, hJ, hvJ⟩ := GM16.exists_bridge_of_mem_vertexSet hH hv.1 (hHV ▸ hv.2)
    exact ⟨⟨V(J), J, hJ, rfl⟩, hvJ, hv.2⟩
  let home (v : V) := if hv : v ∈ V(T.G) \ T.Ω.bar then loc ((hinterior v hv).choose) else 0
  refine ⟨b, home, hb, hbLast, ?_⟩
  intro e he
  by_cases heH : e ∈ E(H)
  · obtain ⟨i, hi⟩ := hHE e heH
    exact ⟨i, fun v hv => Or.inr (Or.inl (hi v hv))⟩
  obtain ⟨J, hJ, heJ⟩ := GM16.exists_bridge_of_mem_edgeSet hH he heH
  let P : Pieces := ⟨V(J), J, hJ, rfl⟩
  refine ⟨loc P, fun v hv => ?_⟩
  have hvJ : v ∈ V(J) := by
    obtain ⟨x, y, hxy⟩ := J.exists_isLink_of_mem_edgeSet heJ
    exact (isLink_iff_inc.mp (hxy.mono hJ.2.1)).2.2 v hv |>.elim
      (fun h => h ▸ hxy.left_mem) (fun h => h ▸ hxy.right_mem)
  by_cases hvbar : v ∈ T.Ω.bar
  · rcases (hbar ▸ hvbar : v ∈ range s ∪ range r) with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨j, rfl, hports P j ⟨hvJ, hvbar⟩⟩
    · exact Or.inr (Or.inl ⟨j, rfl, Or.inl (hloc P j ⟨hvJ, hvbar⟩).symm⟩)
  · have hvI : v ∈ V(T.G) \ T.Ω.bar := ⟨hv.vertex_mem, hvbar⟩
    refine Or.inr (Or.inr ⟨fun h => hvbar (hbar ▸ Or.inl h),
      fun h => hvbar (hbar ▸ Or.inr h), ?_⟩)
    have heq : (hinterior v hvI).choose = P := by
      by_contra h
      exact Set.disjoint_left.mp (hinside h) (hinterior v hvI).choose_spec ⟨hvJ, hvbar⟩
    simp only [home, dite_eq_left hvI, heq]

/-- Paste a scheduled annular band at a slit whose inner end lies in
a gap. Every internal gap pays for at most two band traversers, and
the gap at the slit pays only for its ring foot. -/
theorem splice_scheduled_annular_band {p q : ℕ} (hq : 0 < q)
    {G A B B₀ : Graph V E} (hA : A ≤ G) (hB : B ≤ G) (hB₀ : B₀ ≤ B)
    (hG : subgraphUnion G A B = G) (hV : V(B₀) = V(B)) (hfinite : V(G).Finite)
    (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (hrB : range r ⊆ V(B₀))
    (hcommon : V(A) ∩ V(B) ⊆ range s)
    (hwrap : ∀ e ∈ E(B) \ E(B₀), ∀ v, B.Inc e v → v = r (Fin.last q) ∨ v = r 0)
    (a : BoundaryArcs V p) (ha : a.CoversEdges A) (has : ∀ i, i ∈ a.slots (s i))
    (b : Fin (q + 1) → Fin (p + 1)) (hb : Monotone b) (hLast : b (Fin.last q) = Fin.last p)
    (d : BoundaryArcs V q) (hd : d.CoversEdges B₀)
    (hdr : ∀ i, i ∈ d.slots (r i))
    (hds : ∀ j i, j ≤ b i → (∀ k < i, b k ≤ j) → i ∈ d.slots (s j))
    (hdload : ∀ i, (d.traversers V(B₀) i).ncard ≤ 2)
    (hdzero : d.traversers V(B₀) (Fin.last q) = ∅) :
    ∃ c : BoundaryArcs V q, c.CoversEdges G ∧ (∀ i, i ∈ c.slots (r i)) ∧
      (∀ i, (c.traversers V(G) i).ncard ≤ (a.traversers V(A) (b i)).ncard + 2) ∧
      (c.traversers V(G) (Fin.last q)).ncard ≤
        (a.traversers V(A) (Fin.last p)).ncard + 1 := by
  obtain ⟨e, he, hes, hel⟩ := close_outer_bank hq r hB₀ hV hwrap d hd hdr
  obtain ⟨f, hfb⟩ := annular_block_adjoint hb hLast
  obtain ⟨c, hc, _, hcr, hcl⟩ := a.splice e hA hB hG hfb ha he (by
    intro v hv
    obtain ⟨j, rfl⟩ := hcommon hv
    refine ⟨j, has j, hes _ (hds j (f j) ((hfb j (f j)).mp le_rfl) ?_)⟩
    intro k hk
    by_contra! hk'
    exact hk.not_ge ((hfb j k).mpr hk'.le))
  have hload (i : Fin (q + 1)) :
      (c.traversers V(G) i).ncard ≤
        (a.traversers V(A) (b i)).ncard + (e.traversers V(B) i).ncard := by
    refine (ncard_le_ncard (hcl i) ?_).trans (ncard_union_le _ _)
    exact (hfinite.subset fun _ hv => hA.vertexSet_mono hv.1).union
      (hfinite.subset fun _ hv => hB.vertexSet_mono hv.1)
  have hshell (i : Fin (q + 1)) (hi : i ≠ Fin.last q) : (e.traversers V(B) i).ncard ≤ 2 := by
    have hsub : e.traversers V(B) i ⊆ d.traversers V(B₀) i :=
      fun _ hv => (hel i hv).resolve_right fun h => hi h.2
    exact (ncard_le_ncard hsub (hfinite.subset fun _ hv => hB.vertexSet_mono (hV ▸ hv.1))).trans
      (hdload i)
  have hslit : (e.traversers V(B) (Fin.last q)).ncard ≤ 1 := by
    have hsub : e.traversers V(B) (Fin.last q) ⊆ {r (Fin.last q)} :=
      fun v hv => ((hel _ hv).resolve_left (fun h => (hdzero ▸ h : v ∈ (∅ : Set V)).elim)).1
    simpa only [ncard_singleton] using ncard_le_ncard hsub (finite_singleton _)
  refine ⟨c, hc, fun i => hcr _ (hV ▸ hrB (mem_range_self i)) (hes _ (hdr i)), ?_, ?_⟩
  · intro i
    by_cases hi : i = Fin.last q
    · subst i
      exact (hload _).trans (Nat.add_le_add_left (hslit.trans (by decide)) _)
    · exact (hload _).trans (Nat.add_le_add_left (hshell i hi) _)
  · rw [← hLast]
    exact (hload _).trans (Nat.add_le_add_left hslit _)

/-- Schedule and paste an annular band when the slit has no old
boundary foot. The old arcs may themselves cross the slit. -/
theorem splice_ordered_annular_band {p q : ℕ} (hq : 0 < q)
    {G A B B₀ : Graph V E} (hA : A ≤ G) (hB : B ≤ G) (hB₀ : B₀ ≤ B)
    (hG : subgraphUnion G A B = G) (hV : V(B₀) = V(B)) (hfinite : V(G).Finite)
    (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (hs : Function.Injective s) (hr : Function.Injective r)
    (hsB : range s ⊆ V(B₀)) (hrB : range r ⊆ V(B₀))
    (hsep : Disjoint (range s) (range r))
    (hcommon : V(A) ∩ V(B) ⊆ range s)
    (hwrap : ∀ e ∈ E(B) \ E(B₀), ∀ v, B.Inc e v → v = r (Fin.last q) ∨ v = r 0)
    (a : BoundaryArcs V p) (ha : a.CoversEdges A) (has : ∀ i, i ∈ a.slots (s i))
    (b : Fin (q + 1) → Fin (p + 1)) (hb : Monotone b) (hLast : b (Fin.last q) = Fin.last p)
    (home : V → Fin (q + 1))
    (hedge : ∀ e ∈ E(B₀), ∃ i : Fin (q + 1), ∀ v, B₀.Inc e v →
      (∃ j, s j = v ∧ j ≤ b i ∧ ∀ k < i, b k ≤ j) ∨
      (∃ j, r j = v ∧ (j = i ∨ j.val + 1 = i.val)) ∨
      (v ∉ range s ∧ v ∉ range r ∧ home v = i)) :
    ∃ c : BoundaryArcs V q, c.CoversEdges G ∧ (∀ i, i ∈ c.slots (r i)) ∧
      (∀ i, (c.traversers V(G) i).ncard ≤ (a.traversers V(A) (b i)).ncard + 2) ∧
      (c.traversers V(G) (Fin.last q)).ncard ≤
        (a.traversers V(A) (Fin.last p)).ncard + 1 := by
  obtain ⟨band, hband, hbr, hbs, hbl, hzero⟩ := BoundaryArcs.band_schedule
    s r hs hr hsB hrB b hb hLast (fun j i he =>
      (Set.disjoint_left.mp hsep (mem_range_self j) (he.symm ▸ mem_range_self i)).elim) home hedge
  refine splice_scheduled_annular_band hq hA hB hB₀ hG hV hfinite s r hrB hcommon hwrap
    a ha has b hb hLast band hband hbr hbs (fun i => ?_) hzero
  refine (ncard_le_ncard (hbl i) ((finite_singleton _).insert _)).trans ?_
  simpa only [ncard_singleton] using ncard_insert_le (s (b i)) ({r i} : Set V)

/-- After opening the annulus at an old foot, glue its two copies and
close the outer bank. The two extra wrap occurrences fit the same
two-vertex budget as the internal gaps. -/
theorem splice_annular_band_at_split_foot {p q : ℕ} (hq : 0 < q)
    {G A B B₀ : Graph V E} (hA : A ≤ G) (hB : B ≤ G) (hB₀ : B₀ ≤ B)
    (hG : subgraphUnion G A B = G) (hV : V(B₀) = V(B)) (hfinite : V(G).Finite)
    (s : Fin (p + 1) → V) (r : Fin (q + 1) → V) (hs₀ : s 0 ∈ V(B₀)) (hr : range r ⊆ V(B₀))
    (hcommon : V(A) ∩ V(B) ⊆ range s)
    (hwrap : ∀ e ∈ E(B) \ E(B₀), ∀ v, B.Inc e v → v = r (Fin.last q) ∨ v = r 0)
    (a : BoundaryArcs V p) (ha : a.CoversEdges A) (has : ∀ i, i ∈ a.slots (s i))
    (b : Fin (q + 1) → Fin (p + 2)) (hb : Monotone b)
    (hLast : b (Fin.last q) = Fin.last (p + 1))
    (d : BoundaryArcs (Option V) q) {X : Set (Option V)} (hX : X.Finite)
    (hXv : ∀ v ∈ V(B₀), some v ∈ X) (hnone : none ∈ X)
    (hcover : ∀ e ∈ E(B₀), ∃ i, ∀ v, B₀.Inc e v →
      ∃ x : Option V, x.getD (s 0) = v ∧ i ∈ d.slots x)
    (hdr : ∀ i, i ∈ d.slots (some (r i)))
    (hdports : ∀ j : Fin (p + 1), ∀ i, j.castSucc ≤ b i →
      (∀ k < i, b k ≤ j.castSucc) → i ∈ d.slots (some (s j)))
    (hdend : Fin.last q ∈ d.slots none)
    (hdload : ∀ i, (d.traversers X i).ncard ≤ 2)
    (hdzero : d.traversers X (Fin.last q) = ∅) :
    ∃ c : BoundaryArcs V q, c.CoversEdges G ∧ (∀ i, i ∈ c.slots (r i)) ∧
      ∀ i, ∃ j : Fin (p + 1),
        (c.traversers V(G) i).ncard ≤ (a.traversers V(A) j).ncard + 2 := by
  have hdstart : (0 : Fin (q + 1)) ∈ d.slots (some (s 0)) :=
    hdports 0 0 (Fin.zero_le _) (fun k hk => (Fin.not_lt_zero k hk).elim)
  obtain ⟨e₀, he₀, hes₀, hel₀⟩ :=
    identify_split_old_foot hq (s 0) d hXv hnone hs₀ hdstart hdend hcover
  have her₀ (i : Fin (q + 1)) : i ∈ e₀.slots (r i) := hes₀ (some (r i)) (hdr i)
  obtain ⟨e, he, hes, hel⟩ := close_outer_bank hq r hB₀ hV hwrap e₀ he₀ her₀
  let g (i : Fin (q + 1)) : Fin (p + 1) := ⟨min (b i).val p, (min_le_right _ _).trans_lt (Nat.lt_succ_self _)⟩
  have hg : Monotone g := by
    intro i j hij
    change min (b i).val p ≤ min (b j).val p
    exact min_le_min (hb hij) le_rfl
  have hgLast : g (Fin.last q) = Fin.last p := by
    apply Fin.ext
    simp [g, hLast]
  obtain ⟨f, hfg⟩ := annular_block_adjoint hg hgLast
  have hport (j : Fin (p + 1)) : f j ∈ d.slots (some (s j)) := by
    apply hdports
    · have hj := (hfg j (f j)).mp le_rfl
      change j.val ≤ min (b (f j)).val p at hj
      change j.val ≤ (b (f j)).val
      exact hj.trans (min_le_left _ _)
    · intro k hk
      have hlt : g k < j := lt_of_not_ge (fun h => hk.not_ge ((hfg j k).mpr h))
      change min (b k).val p < j.val at hlt
      have hj := Fin.le_last j
      change j.val ≤ p at hj
      change (b k).val ≤ j.val
      omega
  obtain ⟨c, hc, _, hcr, hcl⟩ := a.splice e hA hB hG hfg ha he (by
    intro v hv
    obtain ⟨j, rfl⟩ := hcommon hv
    exact ⟨j, has j, hes _ (hes₀ (some (s j)) (hport j))⟩)
  have finA := hfinite.subset hA.vertexSet_mono
  have finB := hfinite.subset hB.vertexSet_mono
  let F (i : Fin (q + 1)) := (fun x : Option V => x.getD (s 0)) '' d.traversers X i
  have hFs (i : Fin (q + 1)) : (d.traversers X i).Finite := hX.subset fun _ hv => hv.1
  have hshell (i : Fin (q + 1)) : (e.traversers V(B) i).ncard ≤ 2 := by
    by_cases hi : i = Fin.last q
    · subst i
      have hsub : e.traversers V(B) (Fin.last q) ⊆ {s 0, r (Fin.last q)} := by
        intro v hv
        rcases hel _ hv with hh | hh
        · rcases hel₀ _ hh with ⟨x, hx, _⟩ | hh
          · exact (hdzero ▸ hx : x ∈ (∅ : Set (Option V))).elim
          · exact Or.inl hh.1
        · exact Or.inr hh.1
      exact (ncard_le_ncard hsub ((finite_singleton _).insert _)).trans
        (by simpa only [ncard_singleton] using ncard_insert_le (s 0) ({r (Fin.last q)} : Set V))
    · have hsub : e.traversers V(B) i ⊆ F i := fun _ hv =>
        (hel₀ i ((hel i hv).resolve_right fun h => hi h.2)).resolve_right fun h => hi h.2
      exact (ncard_le_ncard hsub ((hFs i).image _)).trans
        ((ncard_image_le (hFs i)).trans (hdload i))
  refine ⟨c, hc, fun i => hcr _ (hV ▸ hr (mem_range_self i)) (hes _ (her₀ i)), fun i => ⟨g i, ?_⟩⟩
  have hfin : (a.traversers V(A) (g i) ∪ e.traversers V(B) i).Finite :=
    (finA.subset fun _ h => h.1).union (finB.subset fun _ h => h.1)
  exact (ncard_le_ncard (hcl i) hfin).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add_left (hshell i) _))

variable {S U : Society V E} {N : Neighborhood V E}

/-- The annular graph meets the old core exactly at its drawn frontier
vertices. Its edges on the old frontier already belong to the core. -/
theorem annular_core_split (hcomp : S.IsComposition U N) (P : Presentation N)
    (hinner : IsClosedDisc P.Δ₀) {D R : Set EuclideanPlane} (hD : IsClosedDisc D)
    (hR : IsClosed R) (hDR : D ⊆ R) (h₀D : P.Δ₀ ⊆ D) (hN : IsNormal P.Γ D) :
    let A := coreInDisc S U P D
    let B := graphInDisc P.Γ (R \ interior D)
    let G := coreInDisc S U P R
    A ≤ G ∧ B ≤ G ∧ subgraphUnion G A B = G ∧
      V(A) ∩ V(B) = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier D} := by
  intro A B G
  have hL : IsClosed (R \ interior D) := hR.sdiff isOpen_interior
  have hA : A ≤ G := coreInDisc_mono hcomp P hD.isCompact.isClosed hR hDR
  have hBN : B ≤ N.G := graphInDisc_le P.Γ _
  have hGN := (graphInDisc_le P.Γ R).trans hcomp.1.1.2.1
  have hG := coreInDisc_le hcomp P R
  have hBG : B ≤ graphInDisc P.Γ R :=
    le_graphInDisc_of_drawing P.Γ hR hBN
      ((graphInDisc_drawing P.Γ hL).trans sdiff_subset)
  have hB : B ≤ G := hBG.trans (le_subgraphUnion_right hcomp.1.1.1 hGN)
  have hDcup : D ∪ (R \ interior D) = R := by
    refine (union_subset hDR sdiff_subset).antisymm ?_
    intro x hx
    by_cases h : x ∈ D
    · exact Or.inl h
    · exact Or.inr ⟨hx, fun hi => h (interior_subset hi)⟩
  have hEq : subgraphUnion S.G A B = G := by
    rw [← coreInDisc_union hcomp P hD hN hL, hDcup]
  refine ⟨hA, hB, (Compatible.of_le_le (subgraphUnion_le hA hB) le_rfl).ext ?_ ?_, ?_⟩
  · rw [vertexSet_subgraphUnion, ← hEq, vertexSet_subgraphUnion]
  · rw [edgeSet_subgraphUnion hA hB, ← hEq, edgeSet_subgraphUnion (coreInDisc_le hcomp P D)
      (hBN.trans hcomp.1.1.2.1)]
  · change V(coreInDisc S U P D) ∩ V(graphInDisc P.Γ (R \ interior D)) = _
    rw [coreInDisc, vertexSet_subgraphUnion, vertexSet_graphInDisc, vertexSet_graphInDisc,
      hD.isCompact.isClosed.frontier_eq]
    ext v
    constructor
    · rintro ⟨hvU | hvD, hvN, hvL⟩
      · have hbar : v ∈ N.Ω₀.bar := hcomp.2.2.1.symm ▸ hcomp.2.2.2.symm ▸ ⟨hvU, hvN⟩
        have hin := (P.mem_bd_Δ₀_iff v hvN).mpr hbar |>.trans
          ((subBd_subset_of_isClosed hinner.isCompact.isClosed).trans h₀D)
        exact ⟨hvN, fun _ hx => ⟨hin hx, (hvL hx).2⟩⟩
      · exact ⟨hvN, fun _ hx => ⟨hvD.2 hx, (hvL hx).2⟩⟩
    · rintro ⟨hvN, hv⟩
      exact ⟨Or.inr ⟨hvN, fun _ hx => (hv hx).1⟩, hvN, fun _ hx => ⟨hDR (hv hx).1, (hv hx).2⟩⟩

/-- If an annular circuit separates the two banks, tightness forces
it to meet the old frontier at a vertex. This allows a slit to end
at an old foot when there is no open gap at the inner bank. -/
theorem separating_annular_circuit_meets_old_frontier
    (hcomp : S.IsComposition U N) (P : Presentation N)
    {s d : ℕ} {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (W : WeightedCut S U P C R d) {i : Fin s}
    (hprior : ∀ j < i, R j ⊆ W.disc)
    (hmin : ∀ (J : Graph V E) (F : Set EuclideanPlane), IsGraphCircuit N.G J →
      IsClosedDisc F → discBd F = graphDrawingSubgraphU P.Γ J →
      P.Δ₀ ⊆ F → F ⊆ R i → (∀ j < i, R j ⊆ interior F) → F = R i)
    {J : Graph V E} (hJ : IsGraphCircuit N.G J)
    {F : Set EuclideanPlane} (hF : IsClosedDisc F)
    (hbd : discBd F = graphDrawingSubgraphU P.Γ J) (hFR : F ⊆ R i) (hne : F ≠ R i)
    (hsep : Disjoint (interior W.disc) (discBd F))
    (hinside : (interior W.disc ∩ F).Nonempty)
    (hedges : Disjoint E(J) E(coreInDisc S U P W.disc)) :
    (V(J) ∩ W.Ω.bar).Nonempty := by
  have hpre : IsPreconnected (interior W.disc) :=
    (interior_eq_discInt_plane W.closedDisc).symm ▸ W.closedDisc.isPreconnected_discInt
  have hDF : W.disc ⊆ F := by
    have hin : interior W.disc ⊆ interior F := by
      rcases subset_interior_or_compl hF hpre hsep with h | h
      · exact h
      · obtain ⟨x, hx, hxF⟩ := hinside
        exact (h hx hxF).elim
    exact (closure_interior_of_isClosedDisc W.closedDisc) ▸
      closure_minimal (hin.trans interior_subset) hF.isCompact.isClosed
  have hmeet : (W.disc ∩ discBd F).Nonempty := by
    by_contra hn
    have hDint : W.disc ⊆ interior F := by
      intro x hx
      by_contra h
      exact hn ⟨x, hx, frontier_eq_discBd_plane hF ▸
        (hF.isCompact.isClosed.frontier_eq.symm ▸ ⟨hDF hx, h⟩ : x ∈ frontier F)⟩
    exact hne (hmin J F hJ hF hbd (W.inner.trans hDF) hFR
      (fun j hj => (hprior j hj).trans hDint))
  obtain ⟨z, hzD, hzF⟩ := hmeet
  have hzfront : z ∈ frontier W.disc :=
    W.closedDisc.isCompact.isClosed.frontier_eq.symm ▸
      ⟨hzD, fun h => Set.disjoint_left.mp hsep h hzF⟩
  rcases mem_subgraphU_cases P.Γ hJ.1 (hbd ▸ hzF) with ⟨v, hv, rfl⟩ | ⟨e, he, hz, _⟩
  · have hvN := hJ.1.vertexSet_mono hv
    exact ⟨v, hv, W.boundary.symm ▸ ⟨hvN, fun _ hx => (mem_vertexSet_iff P.Γ hvN).mp hx ▸ hzfront⟩⟩
  · have heN := hJ.1.edgeSet_mono he
    have heD := W.normal e heN ⟨z, hz, hzfront⟩
    have heG : e ∈ E(graphInDisc P.Γ W.disc) := by
      rw [edgeSet_graphInDisc P.Γ W.closedDisc.isCompact.isClosed]
      exact ⟨heN, heD.trans W.closedDisc.isCompact.isClosed.frontier_subset⟩
    have hG : graphInDisc P.Γ W.disc ≤ coreInDisc S U P W.disc :=
      le_subgraphUnion_right hcomp.1.1.1 ((graphInDisc_le P.Γ _).trans hcomp.1.1.2.1)
    exact (Set.disjoint_left.mp hedges he (hG.edgeSet_mono heG)).elim

private theorem onePoint_exterior_cap {R : Set EuclideanPlane} (hR : IsClosedDisc R) :
    ∃ K : Set (OnePoint EuclideanPlane), IsClosedDisc K ∧
      discBd K = OnePoint.some '' discBd R ∧
      OnePoint.some '' R ∪ K = univ ∧ OnePoint.some '' R ∩ K = discBd K := by
  let ι : EuclideanPlane → OnePoint EuclideanPlane := OnePoint.some
  have hι := OnePoint.isOpenEmbedding_coe (X := EuclideanPlane)
  have hs : IsSphere (OnePoint EuclideanPlane) := ⟨Homeomorph.refl _⟩
  obtain ⟨hR', hbR'⟩ := isClosedDisc_image_injOn hR hR.isCompact
    hι.continuous.continuousOn hι.injective.injOn
  obtain ⟨A, B, _, hA, hB, hAb, hBb, hcover, hmeet, _, hu⟩ :=
    sphere_disc (OnePoint EuclideanPlane) hs (discBd (ι '' R)) hR'.isOArc_discBd
  rcases hu _ hR' rfl with h | h
  · exact ⟨B, hB, hBb.trans hbR', h ▸ hcover, by rw [h, hmeet, hBb]⟩
  · exact ⟨A, hA, hAb.trans hbR', h ▸ (union_comm B A ▸ hcover),
      by rw [h, inter_comm, hmeet, hAb]⟩

/-- In a strictly nested annulus, delete the old core edges and the
ring edges from the shell. The remaining drawing has a slit between
the banks meeting it only, possibly, at its inner end vertex. -/
theorem exists_strict_annular_shell_slit
    (hcomp : S.IsComposition U N) (P : Presentation N)
    {s d : ℕ} {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (W : WeightedCut S U P C R d) {i : Fin s}
    (hprior : ∀ j < i, R j ⊆ W.disc)
    (hR : IsClosedDisc (R i)) (hW : W.disc ⊆ interior (R i))
    (hC : IsGraphCircuit N.G (C i)) (hCbd : discBd (R i) = graphDrawingSubgraphU P.Γ (C i))
    (hmin : ∀ (J : Graph V E) (F : Set EuclideanPlane), IsGraphCircuit N.G J →
      IsClosedDisc F → discBd F = graphDrawingSubgraphU P.Γ J →
      P.Δ₀ ⊆ F → F ⊆ R i → (∀ j < i, R j ⊆ interior F) → F = R i)
    {B : Graph V E} (hB : B ≤ N.G)
    (hband : graphDrawingSubgraphU P.Γ B ⊆ R i \ interior W.disc)
    (hBold : Disjoint E(B) E(coreInDisc S U P W.disc)) (hBring : Disjoint E(B) E(C i)) :
    ∃ (K L : Set (OnePoint EuclideanPlane)) (x y : OnePoint EuclideanPlane),
      IsClosedDisc K ∧ discBd K = OnePoint.some '' discBd (R i) ∧
      OnePoint.some '' (R i) ∪ K = univ ∧ OnePoint.some '' (R i) ∩ K = discBd K ∧
      IsLineWithEnds L x y ∧ x ∈ OnePoint.some '' discBd W.disc ∧ y ∈ discBd K ∧
      L ∩ (OnePoint.some '' W.disc) = {x} ∧ L ∩ K = {y} ∧
      ∀ z ∈ L ∩ (OnePoint.some '' graphDrawingSubgraphU P.Γ B),
        z = x ∧ ∃ v ∈ V(B), z = OnePoint.some (vertexPt P.Γ v) := by
  classical
  let ι : EuclideanPlane → OnePoint EuclideanPlane := OnePoint.some
  have hι := OnePoint.isOpenEmbedding_coe (X := EuclideanPlane)
  have hs : IsSphere (OnePoint EuclideanPlane) := ⟨Homeomorph.refl _⟩
  have hS := (GM11.IsSphere.isClosedSurface hs).1
  obtain ⟨K, hK, hbK, hcov, hcap⟩ := onePoint_exterior_cap hR
  obtain ⟨hD, hbD⟩ := isClosedDisc_image_injOn W.closedDisc W.closedDisc.isCompact
    hι.continuous.continuousOn hι.injective.injOn
  obtain ⟨Γ₀, hΓ₀, _, _, hΓ₀v, _, _, hΓ₀sub⟩ := GraphDrawing.ofSubgraph P.Γ hB
  have hcompact := hR.isCompact.of_isClosed_subset Γ₀.drawing.isClosed_U
    (hΓ₀.symm ▸ hband.trans sdiff_subset)
  obtain ⟨Γ₁, hΓ₁, _, hΓ₁v, _, _, hΓ₁sub⟩ := GraphDrawing.transportOn Γ₀ hcompact
    (f := ι) hι.continuous.continuousOn hι.injective.injOn
  have hΓband : Γ₁.drawing.U ⊆ ι '' (R i \ interior W.disc) := by
    rw [hΓ₁, hΓ₀]
    exact image_mono hband
  have hDK : Disjoint (ι '' W.disc) K := Set.disjoint_left.mpr (by
    rintro _ ⟨z, hzD, rfl⟩ hzK
    have hzB := hbK ▸ (hcap ▸ (show ι z ∈ (ι '' R i) ∩ K from
      ⟨mem_image_of_mem _ (interior_subset (hW hzD)), hzK⟩) : ι z ∈ discBd K)
    obtain ⟨q, hq, heq⟩ := hzB
    have : z ∈ frontier (R i) := frontier_eq_discBd_plane hR ▸ (hι.injective heq ▸ hq)
    exact this.2 (hW hzD))
  have hDoff : Disjoint (discInt (ι '' W.disc)) Γ₁.drawing.U := Set.disjoint_left.mpr (by
    rintro _ hz hU
    obtain ⟨z, hzR, rfl⟩ := hΓband hU
    have hzD : z ∈ W.disc := by
      obtain ⟨q, hq, heq⟩ := hz.1
      exact hι.injective heq ▸ hq
    exact hz.2 (hbD.symm ▸ mem_image_of_mem ι
      (frontier_eq_discBd_plane W.closedDisc ▸ ⟨subset_closure hzD, hzR.2⟩)))
  have hKoff : Disjoint (discInt K) Γ₁.drawing.U := Set.disjoint_left.mpr (by
    intro z hz hU
    exact hz.2 (hcap ▸ ⟨image_mono sdiff_subset (hΓband hU), hz.1⟩))
  obtain ⟨Ainf, hAinf, _⟩ := GM11.exists_region_of_notMem
    (Γ := Γ₁.drawing) (x := OnePoint.infty) (by rw [hΓ₁]; simp [ι])
  let M : GM03.PlanarDrawing B := ⟨OnePoint EuclideanPlane, hS, hs, Γ₁, Ainf, hAinf⟩
  have hfoot : ∀ p ∈ discInt (ι '' W.disc), ∀ a ∈ discInt K,
      ∀ (J' : Drawing (OnePoint EuclideanPlane)) (F' : Set (OnePoint EuclideanPlane)),
        J'.IsCircuit → J'.IsSubdrawing Γ₁.drawing → IsClosedDisc F' → discBd F' = J'.U →
        a ∈ F' → p ∉ F' → (J'.V ∩ discBd (ι '' W.disc)).Nonempty := by
    intro p hp a ha J' F' hJ' hJ'Γ hF' hbF' haF' hpF'
    have htypes := GM03.nonempty_of_circuit_subdrawing M hJ' hJ'Γ
    let : Nonempty V := htypes.1
    let : Nonempty E := htypes.2
    let m := GM03.gmap_of_planarDrawing M
    let J := m.sub J'.toGraph
    have hC' := GM14.isGraphCircuit_of_isCircuit hJ' hJ'Γ
    have hJB := m.circuit hC'
    have hJN : IsGraphCircuit N.G J := ⟨hJB.1.trans hB, hJB.2⟩
    have hJU' : graphDrawingSubgraphU Γ₁ J = J'.U :=
      GM03.graphDrawingSubgraphU_gmap_sub M hJ'Γ hC'.1
    rw [hΓ₁sub, hΓ₀sub J hJB.1] at hJU'
    have hJO : IsOArc (graphDrawingSubgraphU P.Γ J) := by
      obtain ⟨φ⟩ := GM11.IsCircuit.isOArc_U hJ'
      exact ⟨(φ.trans (Homeomorph.setCongr hJU'.symm)).trans
        (hι.isEmbedding.homeomorphImage _).symm⟩
    have hShell := (graphDrawingSubgraphU_mono P.Γ hJB.1).trans hband
    obtain ⟨F, ⟨hFR, hF, hbF, -⟩, -⟩ :=
      disc_oArc (R i) (graphDrawingSubgraphU P.Γ J) hR (hShell.trans sdiff_subset) hJO
    obtain ⟨hFs, hbFs⟩ := isClosedDisc_image_injOn hF hF.isCompact
      hι.continuous.continuousOn hι.injective.injOn
    have hbFs' : discBd (ι '' F) = J'.U := hbFs.trans ((congrArg (image ι) hbF).trans hJU')
    have haFs : a ∉ ι '' F := fun h => ha.2
      (hcap ▸ ⟨image_mono hFR h, ha.1⟩)
    obtain ⟨F₁, F₂, _, _, _, _, _, hcover, _, _, huniq⟩ :=
      sphere_disc (OnePoint EuclideanPlane) hs J'.U (GM11.IsCircuit.isOArc_U hJ')
    have hpFs : p ∈ ι '' F := by
      have hne : ι '' F ≠ F' := fun h => haFs (h.symm ▸ haF')
      have hp12 : p ∈ F₁ ∪ F₂ := hcover ▸ mem_univ _
      rcases huniq _ hFs hbFs' with hf | hf <;> rcases huniq _ hF' hbF' with hg | hg
      · exact (hne (hf.trans hg.symm)).elim
      · exact hf.symm ▸ hp12.resolve_right (fun h => hpF' (hg.symm ▸ h))
      · exact hf.symm ▸ hp12.resolve_left (fun h => hpF' (hg.symm ▸ h))
      · exact (hne (hf.trans hg.symm)).elim
    have hne : F ≠ R i := by
      intro h
      obtain ⟨e, he⟩ := hC.edgeSet_nonempty
      have heN := hC.1.edgeSet_mono he
      obtain ⟨z, hz⟩ := (graphDrawingEdgeSet_mem P.Γ heN).2.2.1.isConnected.nonempty
      have hzC : z ∈ graphDrawingSubgraphU P.Γ (C i) :=
        Or.inr (mem_iUnion₂.mpr ⟨e, he, subset_closure hz⟩)
      have hzJ : z ∈ graphDrawingSubgraphU P.Γ J := hbF ▸ (h.symm ▸ (hCbd.symm ▸ hzC))
      rcases mem_subgraphU_cases P.Γ hJN.1 hzJ with ⟨u, hu, rfl⟩ | ⟨f, hf, hzf, _⟩
      · exact edgeSet_disjoint_V P.Γ heN hz (vertexPt_mem_V P.Γ (hJN.1.vertexSet_mono hu))
      · have hef := eq_of_mem_edgeSet P.Γ heN (hJN.1.edgeSet_mono hf) hz hzf
        exact Set.disjoint_left.mp hBring (hJB.1.edgeSet_mono (hef.symm ▸ hf)) he
    have hsep : Disjoint (interior W.disc) (discBd F) := Set.disjoint_left.mpr
      fun z hz hz' => (hShell (hbF ▸ hz')).2 hz
    have hinside : (interior W.disc ∩ F).Nonempty := by
      obtain ⟨z, hzF, rfl⟩ := hpFs
      obtain ⟨w, hwD, heq⟩ := hp.1
      refine ⟨z, ?_, hzF⟩
      have hzD : z ∈ W.disc := hι.injective heq ▸ hwD
      rw [interior_eq_discInt_plane W.closedDisc]
      exact ⟨hzD, fun hz => hp.2 (hbD.symm ▸ mem_image_of_mem ι hz)⟩
    obtain ⟨v, hv, hvΩ⟩ := separating_annular_circuit_meets_old_frontier hcomp P W
      hprior hmin hJN hF hbF hFR hne hsep hinside (hBold.mono_left hJB.1.edgeSet_mono)
    have hvB := hJB.1.vertexSet_mono hv
    obtain ⟨z, hz, hzv⟩ : ∃ z ∈ J'.V, GM03.drawingInvV M z = v := hv
    have hzM : z ∈ V(M.drawing.toGraph) := hJ'Γ.1 hz
    have hvz : (Γ₁.iso.vertexEquiv ⟨v, hvB⟩).1 = z := by
      have heq : (⟨v, hvB⟩ : V(B)) = Γ₁.iso.vertexEquiv.symm ⟨z, hzM⟩ := by
        apply Subtype.ext
        simpa [GM03.drawingInvV, hzM, M] using hzv.symm
      rw [heq, Equiv.apply_symm_apply]
    have hdraw (v : V(B)) : (Γ₁.iso.vertexEquiv v).1 = ι (vertexPt P.Γ v.1) := by
      rw [hΓ₁v, hΓ₀v, vertexEquiv_eq_vertexPt]
    refine ⟨z, hz, hbD.symm ▸ ?_⟩
    refine ⟨vertexPt P.Γ v, ?_, (hdraw ⟨v, hvB⟩).symm.trans hvz⟩
    exact frontier_eq_discBd_plane W.closedDisc ▸
      (W.boundary ▸ hvΩ).2 ((mem_vertexSet_iff P.Γ (hB.vertexSet_mono hvB)).mpr rfl)
  obtain ⟨L, x, y, hL, hx, hy, hLD, hLK, hLΓ⟩ :=
    exists_annular_slit hS hs Γ₁.drawing hD hK hDK hDoff hKoff hfoot
  refine ⟨K, L, x, y, hK, hbK, hcov, hcap, hL, hbD ▸ hx, hy, hLD, hLK, ?_⟩
  intro z hz
  have hz' := hLΓ ⟨hz.1, (hΓ₁.trans (congrArg (image ι) hΓ₀)).symm ▸ hz.2⟩
  obtain ⟨v, hv⟩ := Γ₁.iso.vertexEquiv.surjective ⟨z, hz'.1⟩
  refine ⟨hz'.2, v.1, v.2, ?_⟩
  change z = ι (vertexPt P.Γ v.1)
  calc z = (Γ₁.iso.vertexEquiv v).1 := (congrArg Subtype.val hv).symm
    _ = ι (vertexPt P.Γ v.1) := by rw [hΓ₁v, hΓ₀v, vertexEquiv_eq_vertexPt]

/-- At a ring with no edge inside the old cut, an annular transfer
with at most two extra traversers per gap gives a weighted cut at the
ring disc. -/
theorem weighted_cut_at_circuit_of_annular_budget (P : Presentation N)
    {s d : ℕ} {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : ∀ j, IsGraphCircuit N.G (C j)) (hR : ∀ j, IsClosedDisc (R j))
    (hbd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j))
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k))
    (hdisj : Pairwise fun j k => Disjoint V(C j) V(C k))
    (W : WeightedCut S U P C R d) {i : Fin s} (hDR : W.disc ⊆ R i) (hRo : R i ⊆ P.Δ)
    (hno : ∀ e ∈ E(C i), ¬ graphDrawingEdgeSet P.Γ e ⊆ W.disc)
    {φ : Circle ≃ₜ subBd (R i)} {Ω : CyclicPerm V} (hφ : IsClockwiseDiscHomeo (R i) φ)
    (hΩ : Ω.bar = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier (R i)})
    (hag : DrawingAgreesWithOArcHomeo P.Γ Ω (subBd (R i)) φ)
    {q : ℕ} (hq : 0 < q) (r : Fin (q + 1) → V) (hr : Function.Injective r)
    (hrange : range r = Ω.bar) (hclock : Ω.IsClockwiseSeq (List.ofFn r))
    (hlinks : ∀ j, ∃ e, (C i).IsLink e (r j) (r (j + 1)))
    (a : BoundaryArcs V q) (ha : a.CoversEdges (coreInDisc S U P (R i)))
    (har : ∀ j, j ∈ a.slots (r j))
    (hload : ∀ j, ∃ k : Fin (W.n + 1), (a.traversers V(coreInDisc S U P (R i)) j).ncard ≤
      (W.arcs.traversers V(coreInDisc S U P W.disc) k).ncard + 2) :
    ∃ W' : WeightedCut S U P C R d, W'.disc = R i := by
  have hweight (z : Sym2 V) : ringWeight P C R W.disc z ≤ i.val := by
    classical
    unfold ringWeight
    apply Finset.sup_le
    intro k hk
    have hB := (Finset.mem_filter.mp hk).2
    obtain ⟨u, v, e, _, _, he, hfront, _⟩ := hB
    have heD := hfront.trans W.closedDisc.isCompact.isClosed.frontier_subset
    have hki : k < i := by
      by_contra! h
      rcases lt_or_eq_of_le h with hlt | rfl
      · obtain ⟨x, hx⟩ :=
          (graphDrawingEdgeSet_mem P.Γ ((hC k).1.edgeSet_mono he.edge_mem)).2.2.1.isConnected.nonempty
        have hxI : x ∈ interior (R k) := hnest i k hlt (hDR (heD hx))
        have hxB : x ∈ discBd (R k) :=
          (hbd k).symm ▸ graphDrawingEdgeSet_subset_subgraphU_of_mem P.Γ he.edge_mem hx
        exact (interior_eq_discInt_plane (hR k) ▸ hxI).2 hxB
      · exact hno e he.edge_mem heD
    exact hki
  have hpair (j : Fin (q + 1)) : s(r j, r (j + 1)) ∈ ringBoundaryPairs P (R i) (R i) (C i) := by
    obtain ⟨e, he⟩ := hlinks j
    have hne : j ≠ j + 1 := by
      intro h
      have h' := congrArg (· - j) h
      rw [sub_self, add_sub_cancel_left] at h'
      have h'' := congrArg Fin.val h'
      simp [Nat.mod_eq_of_lt (show 1 < q + 1 by omega)] at h''
    refine ⟨r j, r (j + 1), e, hr.ne hne, rfl, he, ?_,
      fun x _ => ⟨univ, isOpen_univ, mem_univ _, rfl⟩⟩
    rw [frontier_eq_discBd_plane (hR i), hbd i]
    exact graphDrawingEdgeSet_subset_subgraphU_of_mem P.Γ he.edge_mem
  let W' : WeightedCut S U P C R d :=
    ⟨R i, hR i, W.inner.trans hDR, hRo, normal_of_circuit_boundary P.Γ (hC i).1 (hR i) (hbd i),
      Ω, hΩ, φ, hφ, hag, q, r, hr, hrange, hclock, a, ha, har, by
      intro j
      rw [ringWeight_eq_of_mem P hdisj (hpair j)]
      obtain ⟨k, hk⟩ := hload j
      have hg := W.gap k
      have hw := hweight s(W.t k, W.t (k + 1))
      omega⟩
  exact ⟨W', rfl⟩

end Paper2.ExtKNTW18Nest
