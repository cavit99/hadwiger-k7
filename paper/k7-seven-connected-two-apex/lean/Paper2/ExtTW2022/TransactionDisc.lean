module

public import Paper2.ExtTW2022.ExteriorTransaction
public import Paper2.ExtTW2022.GroundedRerouting
public import Paper2.ExtTW2022.AnnularGrid
import Paper2.ExtTW2022.CollarObstruction
import Mathlib.Data.Finset.Sort

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 GraphMinor.Surface Paper2.Surfaces Set SimpleGraph

private theorem exterior_walkDrawings_disjoint {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} {Ω : CyclicPerm V}
    {R : TWCylindricalRendition (S := S) G Ω} (hClean : HasCleanCells R)
    {a b c d : V} (P : G.Walk a b) (Q : G.Walk c d)
    (hDis : Disjoint (twWalkVertices P) (twWalkVertices Q))
    (hOff : ∀ e : G.edgeSet, e.val ∈ P.edges → e ∉ R.rendition.dec.cellEdges R.vortex) :
    Disjoint (walkDrawing R.rendition.dec.drawing P) (walkDrawing R.rendition.dec.drawing Q) := by
  let D := R.rendition.dec.drawing
  refine Set.disjoint_left.mpr fun z hzP hzQ => ?_
  have hd := Set.disjoint_left.mp hDis
  rcases mem_walkDrawing D P hzP with ⟨u, hu, rfl⟩ | ⟨e, he, hzE⟩
  · rcases mem_walkDrawing D Q hzQ with ⟨v, hv, heq⟩ | ⟨f, hf, hzF⟩
    · exact hd hu (D.point.injective heq ▸ hv)
    · exact hd hu (Walk.mem_support_of_mem_edges hf ((D.line_vertices _ _).mp hzF))
  · rcases mem_walkDrawing D Q hzQ with ⟨v, hv, rfl⟩ | ⟨f, hf, hzF⟩
    · exact hd (Walk.mem_support_of_mem_edges he ((D.line_vertices _ _).mp hzE)) hv
    · have hne : e ≠ f := by
        rintro rfl
        exact hd (Walk.mem_support_of_mem_edges he (Sym2.out_fst_mem _))
          (Walk.mem_support_of_mem_edges hf (Sym2.out_fst_mem _))
      have hPt : z ∉ range R.point := by
        rintro ⟨v, rfl⟩
        exact hd (Walk.mem_support_of_mem_edges he ((D.line_vertices _ _).mp hzE))
          (Walk.mem_support_of_mem_edges hf ((D.line_vertices _ _).mp hzF))
      exact hOff e he (crossing_edges_mem_vortex hClean hne hzE hzF hPt).1

/-- Trim an exterior transaction to proper chords and sort them by their
first terminal in the separating rim interval. -/
private theorem exists_ordered_exterior_transaction {S V : Type} [TopologicalSpace S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    {m : ℕ} (hm : 2 ≤ m) (P : TWLinkage G Ω.bar Ω.bar m)
    (hDis : Disjoint (range P.first) (range P.last))
    (hNo : ∀ i j k l, ¬ Ω.Crosses (P.first i) (P.first j) (P.last k) (P.last l))
    (hOff : ∀ i e, e ∈ R.rendition.dec.cellEdges R.vortex → e.val ∉ (P.path i).edges) :
    ∃ Q : TWLinkage G Ω.bar Ω.bar m, (∀ i, Q.first i ≠ Q.last i) ∧
      (∀ i, twWalkVertices (Q.path i) ∩ Ω.bar ⊆ {Q.first i, Q.last i}) ∧
      (∀ i e, e.val ∈ (Q.path i).edges → e ∉ R.rendition.dec.cellEdges R.vortex) ∧
      ∀ ⦃i j k⦄, i < j → j < k → Ω.Crosses (Q.first j) (Q.last j) (Q.first i) (Q.first k) := by
  classical
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hFirst : Function.Injective P.first := fun i j he => Classical.byContradiction fun hn =>
    Set.disjoint_left.mp (P.disjoint hn) (P.path i).start_mem_support
      (he.symm ▸ (P.path j).start_mem_support)
  have hTwo : ∃ a ∈ range P.first, ∃ c ∈ range P.first, a ≠ c :=
    ⟨_, mem_range_self i₀, _, mem_range_self i₁, hFirst.ne (fun h =>
      Nat.zero_ne_one (congrArg Fin.val h))⟩
  have hNon : (range P.last).Nonempty := ⟨_, mem_range_self i₀⟩
  have hNo' : ∀ a ∈ range P.first, ∀ c ∈ range P.first, ∀ b ∈ range P.last,
      ∀ d ∈ range P.last, ¬ Ω.Crosses a c b d := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    exact hNo i j k l
  obtain ⟨a,c,X,_,_,_,hSeg,hA,hB,_,O,hX⟩ := exists_segment_between_separated_terminals
    (range_subset_iff.mpr P.first_mem) (range_subset_iff.mpr P.last_mem) hDis hTwo hNon hNo'
  choose u hu v hv w hw hSub hE hTouch using fun i =>
    exists_path_section_between_complementary_contacts (P.path i) (P.isPath i)
      (hA (mem_range_self i)) (hB (mem_range_self i))
  have hNodup : Function.Injective (O.rank ∘ u) := by
    intro i j h
    have he := O.injective (hSeg.1 (hu i)) (hSeg.1 (hu j)) h
    by_contra hn
    exact Set.disjoint_left.mp (P.disjoint hn) (hSub i (w i).start_mem_support)
      (he.symm ▸ hSub j (w j).start_mem_support)
  let s : Finset ℕ := Finset.univ.image (O.rank ∘ u)
  have hs : s.card = m := by simp [s, Finset.card_image_of_injective _ hNodup]
  let f := s.orderEmbOfFin hs
  have hSurj (j : Fin m) : ∃ i : Fin m, O.rank (u i) = f j := by
    have hh := s.orderEmbOfFin_mem hs j
    simpa only [s, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply] using hh
  choose e he using hSurj
  have heInj : Function.Injective e := fun i j h => f.injective ((he i).symm.trans (h ▸ he j))
  let Q : TWLinkage G Ω.bar Ω.bar m :=
    { first := u ∘ e
      last := v ∘ e
      path := fun i => w (e i)
      isPath := fun i => hw (e i)
      first_mem := fun i => hSeg.1 (hu (e i))
      last_mem := fun i => (hv (e i)).1
      disjoint := fun i j h => (P.disjoint (heInj.ne h)).mono (hSub (e i)) (hSub (e j)) }
  refine ⟨Q, ?_, fun i => hTouch (e i), fun i z hz he' => hOff (e i) z he' (hE (e i) hz), ?_⟩
  · intro i h
    change u (e i) = v (e i) at h
    exact (hv (e i)).2 (h ▸ hu (e i))
  intro i j k hij hjk
  have h₁ : O.rank (u (e i)) < O.rank (u (e j)) := by rw [he, he]; exact f.strictMono hij
  have h₂ : O.rank (u (e j)) < O.rank (u (e k)) := by rw [he, he]; exact f.strictMono hjk
  have hBelow (r : Fin m) : O.rank a ≤ O.rank (u (e r)) ∧ O.rank (u (e r)) ≤ O.rank c := by
    have hh := hu (e r)
    rw [hX] at hh
    exact hh.2
  have hOutside : O.rank (v (e j)) < O.rank a ∨ O.rank c < O.rank (v (e j)) := by
    have hh := (hv (e j)).2
    rw [hX] at hh
    have hNot : ¬ (O.rank a ≤ O.rank (v (e j)) ∧ O.rank (v (e j)) ≤ O.rank c) :=
      fun h => hh ⟨(hv (e j)).1, h⟩
    omega
  have h₃ := hBelow i
  have h₄ := hBelow k
  have huR (r : Fin m) : u (e r) ∈ Ω.bar := Q.first_mem r
  have hvR : v (e j) ∈ Ω.bar := Q.last_mem j
  change Ω.Crosses (u (e j)) (v (e j)) (u (e i)) (u (e k))
  rcases hOutside with h | h
  · exact CyclicPerm.Crosses.swap_left Ω
      ((O.crosses_iff hvR (huR j) (huR i) (huR k)
        (by omega) (h₁.trans h₂)).mpr (Or.inl ⟨by omega, h₁, h₂⟩))
  · exact (O.crosses_iff (huR j) hvR (huR i) (huR k)
      (by omega) (h₁.trans h₂)).mpr (Or.inr ⟨h₁, h₂, by omega⟩)

/-- An exterior transaction too large to have at most two paths of each
first-contact level cuts one nest disc strictly inward. All preceding
discs are retained and a node on the old boundary is omitted. -/
theorem exists_inward_disc_of_exterior_transaction {S V : Type} [TopologicalSpace S]
    [T2Space S] [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {n m : ℕ} (N : R.Nest n) (hN : N.IsRendition) (hm : 2 * (n + (n - 1)) < m)
    (P : TWLinkage G Ω.bar Ω.bar m) (hDis : Disjoint (range P.first) (range P.last))
    (hNo : ∀ i j k l, ¬ Ω.Crosses (P.first i) (P.first j) (P.last k) (P.last l))
    (hOff : ∀ i e, e ∈ R.rendition.dec.cellEdges R.vortex → e.val ∉ (P.path i).edges) :
    ∃ (k : Fin n) (F W : Set S) (z : V), IsClosedDisc F ∧ F ⊆ N.disk k ∧
      R.vortex ⊆ F ∧ (∀ l < k, N.disk l ⊆ F) ∧
      discBd F ⊆ discBd (N.disk k) ∪ W ∧ W ⊆ R.support ∧
      z ∈ R.rendition.dec.nodes ∧ R.point z ∈ discBd (N.disk k) ∧ R.point z ∉ F ∧
      (∀ l < k, Disjoint W (N.disk l) ∧ Disjoint W (walkDrawing R.rendition.dec.drawing (N.cycle l).cycle)) ∧
      ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ W = walkDrawing R.rendition.dec.drawing p ∧
        ∀ e ∈ R.rendition.dec.cellEdges R.vortex, e.val ∉ p.edges := by
  classical
  have hn : 0 < n := hN.choose
  obtain ⟨Q, hQNe, hQTouch, hQOff, hCross⟩ := exists_ordered_exterior_transaction (R := R)
    (by omega) P hDis hNo hOff
  let D := R.rendition.dec.drawing
  let W (i : Fin m) := walkDrawing D (Q.path i)
  have hProper (i : Fin m) : W i ∩ discBd R.rendition.disk =
      {R.point (Q.first i), R.point (Q.last i)} :=
    walkDrawing_inter_rim_of_transaction R (Q.path i) (Q.first_mem i) (Q.last_mem i) (hQTouch i)
  have hNot (i : Fin m) : ¬ (Q.path i).Nil := fun h => hQNe i h.eq
  have hLine (i : Fin m) : IsLineWithEnds (W i) (R.point (Q.first i)) (R.point (Q.last i)) :=
    isLineWithEnds_of_exterior_path hClean (Q.path i) (Q.isPath i) (hNot i)
      (fun e he hx => hQOff i e hx he)
  have hSub (i : Fin m) : W i ⊆ R.support := (walkDrawing_properties D (Q.path i)).2.2.2.2
  have hWV (i : Fin m) : Disjoint (W i) (discInt R.vortex) := by
    refine Set.disjoint_left.mpr fun z hz hv => ?_
    obtain ⟨e, he, hz'⟩ := (mem_walkDrawing_iff_mem_edge_arc D (Q.path i) (hNot i)).mp hz
    exact Set.disjoint_left.mp (edge_avoids_vortex_interior hS R (hQOff i e he)) hz' hv
  have hDD : Pairwise (fun i j => Disjoint (W i) (W j)) :=
    fun i _ h => exterior_walkDrawings_disjoint hClean _ _ (Q.disjoint h) (hQOff i)
  have hHits (i : Fin m) : ∃ k, (W i ∩ discBd (N.disk k)).Nonempty := by
    obtain ⟨hn', hRim⟩ := hN
    let k : Fin n := (Fin.last (n - 1)).cast (by omega)
    refine ⟨k, ?_⟩
    rw [N.trace k]
    exact rim_walk_meets_grounded_rim_trace (N.cycle k) hRim (N.disk_closed k)
      (N.disk_le k) (N.trace k) (Q.first_mem i) (Q.last_mem i) (hQNe i) (Q.path i)
  have hFirst (touch : Fin n → Prop) (ht : ∃ k, touch k) :
      ∃ k, touch k ∧ ∀ l < k, ¬ touch l := by
    obtain ⟨k, hk, hmin⟩ := wellFounded_lt.has_min {k | touch k} ht
    exact ⟨k, hk, fun l hl h => hmin l h hl⟩
  choose v hv hvFirst using fun i => hFirst (fun k => (W i ∩ discBd (N.disk k)).Nonempty) (hHits i)
  let C (j : Fin n) := walkDrawing D (N.cycle j).cycle
  have hRawHit (i j) (h : (W i ∩ discBd (N.disk j)).Nonempty) : (W i ∩ C j).Nonempty := by
    obtain ⟨z, hz, hzBd⟩ := h
    obtain ⟨x, _, rfl⟩ := (N.cycle j).trace_drawn_nodes ⟨N.trace j ▸ hzBd, hSub i hz⟩
    obtain ⟨k, hk⟩ := (grounded_trace_vertex_mem_iff (N.cycle j) x).mp (N.trace j ▸ hzBd)
    have hSupport : x ∈ (N.cycle j).vertices := hk ▸ junction_mem_cycle (N.cycle j) k
    obtain ⟨e, he, hx⟩ := ((N.cycle j).cycle.mem_support_iff_exists_mem_edges_of_not_nil
      (N.cycle j).isCycle.not_nil).mp hSupport
    let e' : G.edgeSet := ⟨e, (N.cycle j).cycle.edges_subset_edgeSet he⟩
    exact ⟨_, hz, (mem_walkDrawing_iff_mem_edge_arc D (N.cycle j).cycle (N.cycle j).isCycle.not_nil).mpr
      ⟨e', he, (D.line_vertices e' x).mpr hx⟩⟩
  choose g hg hgFirst using fun i => hFirst (fun k => (W i ∩ C k).Nonempty) ⟨v i, hRawHit i _ (hv i)⟩
  have hg_le (i : Fin m) : g i ≤ v i := le_of_not_gt fun h => hgFirst i (v i) h (hRawHit i _ (hv i))
  have hv_le (i : Fin m) : (v i).val ≤ (g i).val + 1 := by
    by_contra! h
    let j : Fin n := ⟨(g i).val + 1, h.trans (v i).isLt⟩
    have hgj : g i < j := Nat.lt_succ_self _
    have hjv : j < v i := h
    obtain ⟨z, hz, hzC⟩ := hg i
    obtain ⟨e, he, hzE⟩ := (mem_walkDrawing_iff_mem_edge_arc D (N.cycle (g i)).cycle
      (N.cycle (g i)).isCycle.not_nil).mp hzC
    have hzD := (nest_cycle_edge_between_nooses hS N hgj).1 e he hzE
    have hDis : Disjoint (W i) (discBd (N.disk j)) := disjoint_iff_inter_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp (hvFirst i j hjv))
    rcases (N.disk_closed j).side (fun p => (hS.2.2 p).isManifoldPoint) (hLine i).isPreconnected_self hDis with hin | hout
    · have hi := (hProper i).symm ▸ (show R.point (Q.first i) ∈
          ({R.point (Q.first i), R.point (Q.last i)} : Set S) from Or.inl rfl)
      exact (discInt_mono (fun p => (hS.2.2 p).isManifoldPoint) (N.disk_closed j) (N.disk_le j) (hin hi.1)).2 hi.2
    · exact Set.disjoint_left.mp hout hz hzD.1
  choose E hE hRawBound hEBd _ hExtra using fun j => exists_disc_of_drawn_grounded_cycle hS hClean
    (N.cycle j) (N.disk_closed j) (N.disk_le j) (N.surrounds j) (N.trace j)
  have hBad (a b c : Fin m) (hab : a < b) (hbc : b < c)
      (ha : g a = g b) (hc : g c = g b) (hDifferent : g b < v b) : False := by
    let j := g b
    have hMiss : Disjoint (W b) (N.cycle j).trace := N.trace j ▸
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp (hvFirst b j hDifferent))
    have hb₁ : Q.first b ∈ R.rendition.dec.boundary R.rendition.disk := R.rendition.rim ▸ Q.first_mem b
    have hb₂ : Q.last b ∈ R.rendition.dec.boundary R.rendition.disk := R.rendition.rim ▸ Q.last_mem b
    have hIntOff : Disjoint (W b) (discInt (E j)) := disjoint_realized_disc_interior_of_avoids_grounded_trace
      hS (N.cycle j) (N.disk_closed j) (N.disk_le j) (N.trace j) (hExtra j)
      (hLine b) (hSub b) hb₁ hb₂ hMiss
    have hPa := (crosses_iff_pairs_cross_on R.rendition.order
      (Q.first_mem b) (Q.last_mem b) (Q.first_mem a) (Q.first_mem c)).mp (hCross hab hbc)
    obtain ⟨x, hx, hxR⟩ := hg a
    obtain ⟨y, hy, hyR⟩ := hg c
    have hxB : x ∈ discBd (E j) := by
      rw [hEBd j, show j = g a from ha.symm]
      exact hxR
    have hyB : y ∈ discBd (E j) := by
      rw [hEBd j, show j = g c from hc.symm]
      exact hyR
    obtain ⟨p, hp⟩ := (hE j).nonempty_discInt
    obtain ⟨z, hz, hzW, hzSep⟩ := exists_flank_contact_separated_by_chord R.rendition.isDisc
      (hLine b) ((hSub b).trans R.rendition.drawing_le) (hProper b) hPa
      (hLine a).isPreconnected_self (hLine c).isPreconnected_self
      (fun _ h => ⟨R.rendition.drawing_le (hSub a h), Set.disjoint_left.mp (hDD hab.ne) h⟩)
      (fun _ h => ⟨R.rendition.drawing_le (hSub c h), Set.disjoint_left.mp (hDD hbc.ne') h⟩)
      (hLine a).left_mem (hLine c).left_mem hx hy
      ⟨hRawBound j hp.1, fun h => Set.disjoint_left.mp hIntOff h hp⟩
    have hzB : z ∈ E j := discBd_subset _ (hz.elim (fun h => h.symm ▸ hxB) (fun h => h.symm ▸ hyB))
    let U := insert z (discInt (E j))
    have hPre : IsPreconnected U := (hE j).isPreconnected_discInt.subset_closure (subset_insert _ _)
      (insert_subset ((hE j).subset_closure_discInt hzB) subset_closure)
    have hU : U ⊆ R.rendition.disk \ W b := by
      rintro q (rfl | hq)
      · exact ⟨hRawBound j hzB, hzW⟩
      · exact ⟨hRawBound j hq.1, fun h => Set.disjoint_left.mp hIntOff h hq⟩
    exact hzSep U hPre hU (Or.inr hp) (Or.inl rfl)
  let code (i : Fin m) : Fin (n + (n - 1)) :=
    if h : g i = v i then ⟨(g i).val, by have := (g i).isLt; omega⟩
    else ⟨n + (g i).val, by
      have hlt : g i < v i := lt_of_le_of_ne (hg_le i) h
      have hlt' := (v i).isLt
      omega⟩
  have hCode {i j : Fin m} (he : code i = code j) : g i = g j ∧ (g i = v i ↔ g j = v j) := by
    have hh := congrArg Fin.val he
    by_cases hi : g i = v i <;> by_cases hj : g j = v j <;> simp [code, hi, hj] at hh
    · exact ⟨hi.trans ((Fin.ext hh).trans hj.symm), by simp [hi, hj]⟩
    · omega
    · omega
    · exact ⟨Fin.ext hh, by simp [hi, hj]⟩
  obtain ⟨a, b, c, j, hab, hbc, hCodeLevel⟩ :=
    exists_three_paths_with_common_first_level hm (fun i j => code i = j) (fun i => ⟨code i, rfl⟩)
  have hCodeA := hCode (((hCodeLevel a (Or.inl rfl)).1).trans ((hCodeLevel b (Or.inr (Or.inl rfl))).1).symm)
  have hCodeC := hCode (((hCodeLevel c (Or.inr (Or.inr rfl))).1).trans ((hCodeLevel b (Or.inr (Or.inl rfl))).1).symm)
  have hbGood : g b = v b := Classical.byContradiction fun h =>
    hBad a b c hab hbc hCodeA.1 hCodeC.1 (lt_of_le_of_ne (hg_le b) h)
  have haGood := hCodeA.2.mpr hbGood
  have hcGood := hCodeC.2.mpr hbGood
  let k := v b
  have hVa : v a = k := haGood.symm.trans (hCodeA.1.trans hbGood)
  have hVc : v c = k := hcGood.symm.trans (hCodeC.1.trans hbGood)
  have hLevels (i) (hi : i ∈ ({a, b, c} : Set (Fin m))) :
      (W i ∩ discBd (N.disk k)).Nonempty ∧ ∀ l < k, ¬ (W i ∩ discBd (N.disk l)).Nonempty := by
    have hvi : v i = k := hi.elim (fun h => h.symm ▸ hVa) (fun h => h.elim (fun h => h.symm ▸ rfl) (fun h => h.symm ▸ hVc))
    exact ⟨hvi ▸ hv i, hvi ▸ hvFirst i⟩
  obtain ⟨x, hxW, hxD⟩ := (hLevels a (Or.inl rfl)).1
  obtain ⟨y, hyW, hyD⟩ := (hLevels c (Or.inr (Or.inr rfl))).1
  let E := N.disk k
  let K := if 0 < k.val then N.disk ⟨k.val - 1, by have := k.isLt; omega⟩ else R.vortex
  have hK : IsClosedDisc K := by
    dsimp [K]
    split
    · exact N.disk_closed _
    · exact R.rendition.dec.closedDisc _ R.vortex_mem
  have hKE : K ⊆ E := by
    dsimp [K, E]
    split
    · exact N.nested.monotone (by change k.val - 1 ≤ k.val; omega)
    · exact N.surrounds k
  have hEarlier (l : Fin n) (hl : l < k) : Disjoint (W b) (N.disk l) := by
    have hOff : Disjoint (W b) (discBd (N.disk l)) := disjoint_iff_inter_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp ((hLevels b (Or.inr (Or.inl rfl))).2 l hl))
    rcases (N.disk_closed l).side (fun p => (hS.2.2 p).isManifoldPoint)
      (hLine b).isPreconnected_self hOff with h | h
    · have hRim : R.point (Q.first b) ∈ W b ∩ discBd R.rendition.disk :=
        (hProper b).symm ▸ (show R.point (Q.first b) ∈
          ({R.point (Q.first b), R.point (Q.last b)} : Set S) from Or.inl rfl)
      exact False.elim ((discInt_mono (fun p => (hS.2.2 p).isManifoldPoint)
        (N.disk_closed l) (N.disk_le l) (h hRim.1)).2 hRim.2)
    · exact h
  have hKOff : Disjoint (discInt K) (W b) := by
    dsimp [K]
    split
    · rename_i hk
      let l : Fin n := ⟨k.val - 1, by have := k.isLt; omega⟩
      have hl : l < k := by change k.val - 1 < k.val; omega
      exact (hEarlier l hl).symm.mono_left (discInt_subset _)
    · exact (hWV b).symm
  have hAll (l : Fin n) (hl : l < k) : N.disk l ⊆ K := by
    dsimp [K]
    split
    · exact N.nested.monotone (by change l.val ≤ k.val - 1; omega)
    · exact False.elim (by omega)
  have hV : R.vortex ⊆ K := by
    dsimp [K]
    split
    · exact N.surrounds _
    · exact Subset.rfl
  have hPa := (crosses_iff_pairs_cross_on R.rendition.order
    (Q.first_mem b) (Q.last_mem b) (Q.first_mem a) (Q.first_mem c)).mp (hCross hab hbc)
  obtain ⟨p, hp⟩ := hK.nonempty_discInt
  obtain ⟨F,hF,hFE,hFK,hFBd,z,hz,hzBd,hzF⟩ := exists_inward_disc_of_flanking_transactions hS
    R.rendition.isDisc (N.disk_closed k) (N.disk_le k) (hLine b)
    ((hSub b).trans R.rendition.drawing_le) (hProper b) hPa (hLine a).isPreconnected_self
    (hLine c).isPreconnected_self
    (fun _ h => ⟨R.rendition.drawing_le (hSub a h), Set.disjoint_left.mp (hDD hab.ne) h⟩)
    (fun _ h => ⟨R.rendition.drawing_le (hSub c h), Set.disjoint_left.mp (hDD hbc.ne') h⟩)
    (hLine a).left_mem (hLine c).left_mem hxW hyW hxD hyD hK.isPreconnected_discInt
    (discInt_mono (fun p => (hS.2.2 p).isManifoldPoint) hK hKE) hKOff hp
    ((Set.toFinite (range R.point)).subset (fun p hp => by
      have h := (N.cycle k).trace_drawn_nodes ⟨N.trace k ▸ hp.2, hSub b hp.1⟩
      exact image_subset_range _ _ h))
  have hzW : z ∈ R.support := by
    rcases hz with rfl | rfl
    · exact hSub a hxW
    · exact hSub c hyW
  obtain ⟨v, hv, rfl⟩ := (N.cycle k).trace_drawn_nodes ⟨N.trace k ▸ hzBd, hzW⟩
  have hKF : K ⊆ F := hK.subset_closure_discInt.trans
    (closure_minimal (hFK.trans (discInt_subset F)) hF.isClosed)
  exact ⟨k, F, W b, v, hF, hFE, hV.trans hKF, fun l hl => (hAll l hl).trans hKF, hFBd, hSub b,
    hv, hzBd, hzF, (fun l hl => ⟨hEarlier l hl, disjoint_iff_inter_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp (hgFirst b l (hbGood.symm ▸ hl)))⟩),
    Q.first b, Q.last b, Q.path b, Q.isPath b, rfl, fun e he hp => hQOff b e hp he⟩

/-- Under the nest and depth hypotheses of drawn tightness, failure of
tightness gives an inward disc that strictly lowers one node count.
The disc contains the vortex and all earlier nest discs, and its new
boundary pieces lie on one exterior transaction path. -/
theorem isTightDrawn_or_strict_inward_disc {S V : Type} [TopologicalSpace S]
    [T2Space S] [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {n θ : ℕ} (N : R.Nest n) (hN : N.IsRendition) (hn : 2 ≤ n) (hθ : 2 ≤ θ)
    (hSize : n ≤ θ / 2) (hDepth : R.rendition.dec.VortexDepthAtMost R.vortex θ) :
    R.IsTightDrawn θ ∨
    ∃ (k : Fin n) (F W : Set S) (z : V), IsClosedDisc F ∧ F ⊆ N.disk k ∧
      R.vortex ⊆ F ∧ (∀ l < k, N.disk l ⊆ F) ∧
      discBd F ⊆ discBd (N.disk k) ∪ W ∧ W ⊆ R.support ∧
      z ∈ R.rendition.dec.nodes ∧ R.point z ∈ discBd (N.disk k) ∧ R.point z ∉ F ∧
      (∀ l < k, Disjoint W (N.disk l) ∧ Disjoint W (walkDrawing R.rendition.dec.drawing (N.cycle l).cycle)) ∧
      (∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ W = walkDrawing R.rendition.dec.drawing p ∧
        ∀ e ∈ R.rendition.dec.cellEdges R.vortex, e.val ∉ p.edges) ∧
      (R.rendition.dec.nodes ∩ R.rendition.dec.discVertices F).ncard < N.nodeCount k := by
  rcases isTightDrawn_or_exterior_transaction hS R hClean N hn hθ hDepth with ht | hTrans
  · exact Or.inl ht
  obtain ⟨m, hm, P, hDis, hNo, hOff⟩ := hTrans
  obtain ⟨k, F, W, z, hF, hSub, hVor, hNest, hBd, hW, hz, hzBd, hzF, hEarlier, hPath⟩ :=
    exists_inward_disc_of_exterior_transaction hS R hClean N hN (by omega) P hDis hNo hOff
  refine Or.inr ⟨k, F, W, z, hF, hSub, hVor, hNest, hBd, hW, hz, hzBd, hzF, hEarlier, hPath, ?_⟩
  rw [TWCylindricalRendition.Nest.nodeCount]
  refine ncard_lt_ncard ?_ (Set.toFinite _)
  refine Set.ssubset_iff_subset_ne.mpr ⟨inter_subset_inter_right _ (preimage_mono hSub), ?_⟩
  intro he
  have hzOld : z ∈ R.rendition.dec.nodes ∩ R.rendition.dec.discVertices (N.disk k) :=
    ⟨hz, show R.point z ∈ N.disk k from discBd_subset (N.disk k) hzBd⟩
  have hzNew : z ∈ R.rendition.dec.nodes ∩ R.rendition.dec.discVertices F := he.symm ▸ hzOld
  exact hzF hzNew.2

end Paper2.ExtTW2022
