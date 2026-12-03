module

public import Paper2.RuralDrawnWalk
public import GraphMinor.Surface.DomainPair

/-! Three internally disjoint drawn paths cut the facial disc. -/

@[expose] public section

namespace Paper2.DrawnPath

open Set GraphMinor SimpleGraph

variable {V : Type} {G : SimpleGraph V} {X : Set V} {u v : V}
variable {E : HP25.PlaneEmbedding G X}

/-- For two paths with common endpoints, their drawing meets only at
the ends whenever both paths are internally disjoint and one has at least
two edges. -/
theorem lines_common_ends {p q : G.Walk u v} (hp : p.IsPath)
    (hX : walkVertices p ⊆ X) (hY : walkVertices q ⊆ X)
    (hl : 1 < p.length)
    (hm : walkVertices p ∩ walkVertices q ⊆ {u, v}) :
    lines E p p.length ∩ lines E q q.length ⊆ {E.pt u, E.pt v} := by
  have he : Disjoint p.edgeSet q.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e he₀ he₁
    induction e using Sym2.ind with
    | h a b =>
      have ha := hm ⟨p.fst_mem_support_of_mem_edges he₀, q.fst_mem_support_of_mem_edges he₁⟩
      have hb := hm ⟨p.snd_mem_support_of_mem_edges he₀, q.snd_mem_support_of_mem_edges he₁⟩
      have ab := (p.adj_of_mem_edges he₀).ne
      have hs : s(u, v) ∈ p.edges := by
        have ea : a = u ∨ a = v := (mem_insert_iff.mp ha).imp id mem_singleton_iff.mp
        have eb : b = u ∨ b = v := (mem_insert_iff.mp hb).imp id mem_singleton_iff.mp
        rcases ea with ha | ha <;> rcases eb with hb | hb
        · exact (ab (ha.trans hb.symm)).elim
        · simpa [ha, hb] using he₀
        · have hh : s(v, u) ∈ p.edges := by simpa [ha, hb] using he₀
          exact Sym2.eq_swap ▸ hh
        · exact (ab (ha.trans hb.symm)).elim
      exact hl.ne' (hp.length_eq_one_of_mem_edges hs)
  intro z hz
  obtain ⟨x, hx, rfl⟩ := lines_inter_of_edge_disjoint E p q hX hY he hz
  rcases mem_insert_iff.mp (hm hx) with rfl | h
  · exact Or.inl rfl
  · obtain rfl := mem_singleton_iff.mp h
    exact Or.inr rfl

theorem exists_arcMap_of_walk (p : G.Walk u v) (hp : p.IsPath)
    (hX : walkVertices p ⊆ X) (hl : 0 < p.length) :
    ∃ a : unitInterval → ℂ, Surface.IsArcMap a ∧ a 0 = E.pt u ∧ a 1 = E.pt v ∧
      range a = lines E p p.length := by
  obtain ⟨a, h₀, h₁⟩ := isLine_lines E p hp hX hl le_rfl
  let f : unitInterval → ℂ := fun t => (a t).val
  refine ⟨f, ⟨continuous_subtype_val.comp a.continuous, fun _ _ h => a.injective (Subtype.ext h)⟩,
    h₀, h₁.trans (congrArg E.pt p.getVert_length), ?_⟩
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact (a t).property
  · intro h
    exact ⟨a.symm ⟨z, h⟩, congrArg Subtype.val (a.apply_symm_apply ⟨z, h⟩)⟩

/-- Two arcs between the same distinct vertices give the outer rim.
A third arc, inside the rim except for its ends, gives its proper crosscut. -/
theorem exists_cut_of_walks (p q r : G.Walk u v) (uv : u ≠ v)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (Xp : walkVertices p ⊆ X) (Xq : walkVertices q ⊆ X) (Xr : walkVertices r ⊆ X)
    (lp : 1 < p.length) (lr : 1 < r.length)
    (mpq : walkVertices p ∩ walkVertices q ⊆ {u, v})
    (mrp : walkVertices r ∩ walkVertices p ⊆ {u, v})
    (mrq : walkVertices r ∩ walkVertices q ⊆ {u, v})
    (inside : E.U ⊆ Surface.closedInner (lines E p p.length ∪ lines E q q.length)) :
    let F := lines E p p.length ∪ lines E q q.length
    Surface.IsOArc F ∧
      ∃ a b e : unitInterval → ℂ, Surface.IsCut F a b e ∧
        range a = lines E p p.length ∧ range b = lines E q q.length ∧ range e = lines E r r.length := by
  let F := lines E p p.length ∪ lines E q q.length
  obtain ⟨a, ha, ap, aq, haR⟩ := exists_arcMap_of_walk p hp Xp (by omega)
  obtain ⟨b, hb, bp, bq, hbR⟩ := exists_arcMap_of_walk q hq Xq
    (Walk.not_nil_iff_lt_length.mp (fun hn => uv hn.eq))
  obtain ⟨e, he, ep, eq, heR⟩ := exists_arcMap_of_walk r hr Xr (by omega)
  have haMeet {s t} (h : a s = b t) : (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
    have hz : a s ∈ lines E p p.length ∩ lines E q q.length :=
      ⟨haR ▸ mem_range_self s, hbR ▸ h.symm ▸ mem_range_self t⟩
    rcases mem_insert_iff.mp (lines_common_ends hp Xp Xq lp mpq hz) with h₀ | h₁
    · exact Or.inl ⟨ha.2 (h₀.trans ap.symm), hb.2 (h.symm.trans (h₀.trans bp.symm))⟩
    · have h₁ := mem_singleton_iff.mp h₁
      exact Or.inr ⟨ha.2 (h₁.trans aq.symm), hb.2 (h.symm.trans (h₁.trans bq.symm))⟩
  have hu := Xp p.start_mem_support
  have hv := Xp p.end_mem_support
  have hEnds : e 0 ≠ e 1 := fun h => uv (E.injOn hu hv (ep.symm.trans (h.trans eq)))
  have cover : range a ∪ range b = F := by rw [haR, hbR]
  have jordan : Surface.IsOArc F :=
    cover ▸ Surface.oArc_of_two_arcs ha hb (ap.trans bp.symm) (aq.trans bq.symm) (fun _ _ => haMeet)
  refine ⟨jordan, a, b, e, ⟨ha, hb, he, ap.trans ep.symm, aq.trans eq.symm,
    bp.trans ep.symm, bq.trans eq.symm, hEnds, cover, fun _ _ => haMeet, ?_⟩, haR, hbR, heR⟩
  intro t ht₀ ht₁
  have hInk : e t ∈ lines E r r.length := heR ▸ mem_range_self t
  apply (inside (lines_subset_drawing E r Xr hInk)).resolve_right
  intro h
  have hEnds' : e t = E.pt u ∨ e t = E.pt v := by
    rcases h with h | h
    · exact lines_common_ends hr Xr Xp lr mrp ⟨hInk, h⟩
    · exact lines_common_ends hr Xr Xq lr mrq ⟨hInk, h⟩
  rcases hEnds' with h | h
  · exact ht₀ (he.2 (h.trans ep.symm))
  · exact ht₁ (he.2 (h.trans eq.symm))

/-- A connected subset of the facial disc avoiding the divider stays on
the side containing one of its points. -/
theorem cut_side_of_connected {F : Set ℂ} {a b e : unitInterval → ℂ}
    (C : Surface.IsCut F a b e) (J : Surface.IsJordanParts F)
    {Y : Set ℂ} (cY : IsPreconnected Y) (hY : Y ⊆ Surface.closedInner F)
    (away : Disjoint Y (range e)) (first : (Y ∩ range a).Nonempty) :
    Y ⊆ Surface.closedInner (Surface.side a e) := by
  obtain ⟨cover, _, _, inter, _, _⟩ := C.closedInner_facts J
  obtain ⟨JA⟩ := C.oArc_side
  obtain ⟨JB⟩ := C.symm.oArc_side
  let A := Surface.closedInner (Surface.side a e)
  let B := Surface.closedInner (Surface.side b e)
  have closedA : IsClosed A := (Surface.isJordanParts JA).isCompact_closure_inner.isClosed
  have closedB : IsClosed B := (Surface.isJordanParts JB).isCompact_closure_inner.isClosed
  have together : Y ⊆ A ∪ B := cover.symm ▸ hY
  have apart : Disjoint (Y ∩ A) (Y ∩ B) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨hx, ha⟩ ⟨_, hb⟩
    exact Set.disjoint_left.mp away hx (inter ⟨ha, hb⟩)
  have hfirst : (Y ∩ A).Nonempty := by
    obtain ⟨x, hy, hx⟩ := first
    exact ⟨x, hy, Or.inr (Or.inl hx)⟩
  intro z hz
  by_contra hza
  have Ycover : Y ⊆ Aᶜ ∪ Bᶜ := by
    intro x hx
    by_cases ha : x ∈ A
    · exact Or.inr (fun hb => Set.disjoint_left.mp apart ⟨hx, ha⟩ ⟨hx, hb⟩)
    · exact Or.inl ha
  obtain ⟨x, hx, hxA⟩ := hfirst
  have hxB : x ∉ B := fun hb => Set.disjoint_left.mp apart ⟨hx, hxA⟩ ⟨hx, hb⟩
  obtain ⟨t, ht, hta, htb⟩ := cY _ _ closedA.isOpen_compl closedB.isOpen_compl
    Ycover ⟨z, hz, hza⟩ ⟨x, hx, hxB⟩
  exact (together ht).elim hta htb

/-- Disjoint Jordan curves on the same side of a facial boundary enclose
disjoint closed sectors if each has a boundary point outside the other's
closed side. -/
theorem closed_sectors_disjoint {A B : Set ℂ} (JA : Surface.IsOArc A) (JB : Surface.IsOArc B)
    (preB : IsPreconnected B) (disj : Disjoint A B) (hA : (A \ Surface.closedInner B).Nonempty)
    (hB : (B \ Surface.closedInner A).Nonempty) :
    Disjoint (Surface.closedInner A) (Surface.closedInner B) := by
  obtain ⟨a⟩ := JA
  obtain ⟨b⟩ := JB
  have jA := Surface.isJordanParts a
  have jB := Surface.isJordanParts b
  have outer_of_away {F : Set ℂ} (J : Surface.IsJordanParts F) {x : ℂ}
      (h : x ∉ Surface.closedInner F) : x ∈ Surface.outer F := by
    have hm : x ∈ Surface.inner F ∪ Surface.outer F := by
      rw [J.union_eq]
      exact fun he => h (Or.inr he)
    exact hm.resolve_left (fun he => h (Or.inl he))
  obtain ⟨q, hq, hqn⟩ := hB
  have Bout := jA.subset_outer preB disj.symm ⟨q, hq, outer_of_away jA hqn⟩
  have closedA_avoids_B : Disjoint (Surface.closedInner A) B := by
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) hb
    · exact Set.disjoint_left.mp jA.disjoint hx (Bout hb)
    · exact Set.disjoint_left.mp disj hx hb
  have closedA_pre : IsPreconnected (Surface.closedInner A) := by
    rw [Surface.closedInner, ← jA.closure_inner]
    exact jA.isConnected_inner.isPreconnected.closure
  obtain ⟨p, hp, hpn⟩ := hA
  have h := jB.subset_outer closedA_pre closedA_avoids_B ⟨p, Or.inr hp, outer_of_away jB hpn⟩
  apply Set.disjoint_left.mpr
  rintro x hx (hy | hy)
  · exact Set.disjoint_left.mp jB.disjoint hy (h hx)
  · exact Set.disjoint_left.mp closedA_avoids_B hx hy

/-- A transverse arc sits on the required side when it starts strictly
between the two side rungs on the outer rim and meets the divider (if at
all) only at its terminal point. -/
theorem arc_subset_cut_side {F : Set ℂ} {a b e f : unitInterval → ℂ} (C : Surface.IsCut F a b e)
    (J : Surface.IsJordanParts F) (hf : Surface.IsArcMap f)
    (inside : range f ⊆ Surface.closedInner F) (start : f 0 ∈ range a)
    (meet : range f ∩ range e ⊆ {f 1}) (finish : f 1 ∈ range e) :
    range f ⊆ Surface.closedInner (Surface.side a e) := by
  let Y := f '' Iio (1 : unitInterval)
  have pre : IsPreconnected Y :=
    isPreconnected_Iio.image f hf.1.continuousOn
  have away : Disjoint Y (range e) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨t, ht, rfl⟩ he
    have h := hf.2 (mem_singleton_iff.mp (meet ⟨mem_range_self t, he⟩))
    exact (ne_of_lt ht) (congrArg Subtype.val h)
  have sub : Y ⊆ Surface.closedInner F := fun _ ⟨t, _, h⟩ => h ▸ inside (mem_range_self t)
  have h0 : (Y ∩ range a).Nonempty := ⟨f 0, ⟨0, (by change (0 : ℝ) < 1; norm_num), rfl⟩, start⟩
  have place := cut_side_of_connected C J pre sub away h0
  rintro z ⟨t, rfl⟩
  by_cases h : t = 1
  · exact h.symm ▸ Or.inr (Or.inr finish)
  · exact place ⟨t, lt_of_le_of_ne unitInterval.le_one' (fun he => h (Subtype.ext he)), rfl⟩

end Paper2.DrawnPath
