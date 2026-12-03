module

public import Paper2.PlaneEmbeddingTransport
public import GraphMinor.Surface.SurfaceGraph
public import Mathlib.Analysis.Convex.PathConnected

/-! Transport the actual finite plane embedding into a surface drawing. -/

@[expose] public section

namespace Paper2.SurfaceDrawingAdapter

open Set Topology SimpleGraph GraphMinor Surface

variable {V S : Type} {G : SimpleGraph V} {R : Set V}
variable [TopologicalSpace S] [T2Space S]
variable (E : HP25.PlaneEmbedding G R) (i : ℂ → S)

def vertices : Set S := (i ∘ E.pt) '' R

abbrev Edge := {p : V × V // p.1 ∈ R ∧ p.2 ∈ R ∧ G.Adj p.1 p.2}

def closedEdge (e : Edge (G := G) (R := R)) : Set S := i '' E.line e.val.1 e.val.2

def openEdge (e : Edge (G := G) (R := R)) : Set S := closedEdge E i e \ vertices E i

theorem closedEdge_isLine (hi : Function.Injective i) (hc : Continuous i)
    (e : Edge (G := G) (R := R)) :
    IsLineWithEnds (closedEdge E i e) (i (E.pt e.val.1)) (i (E.pt e.val.2)) := by
  obtain ⟨f, left, right⟩ := E.isLine _ e.property.1 _ e.property.2.1 e.property.2.2
  let g : unitInterval → S := i ∘ Subtype.val ∘ f
  have continuous_g : Continuous g := hc.comp (continuous_subtype_val.comp f.continuous)
  have injective_g : Function.Injective g := hi.comp (Subtype.val_injective.comp f.injective)
  have hg : range g = closedEdge E i e := by
    ext z
    exact ⟨fun ⟨t, ht⟩ => ⟨(f t).val, (f t).property, ht⟩,
      fun ⟨z, hz, he⟩ => ⟨f.symm ⟨z, hz⟩, by simpa [g] using he⟩⟩
  exact ⟨(continuous_g.isClosedEmbedding injective_g).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hg), congrArg i left, congrArg i right⟩

theorem closedEdge_inter_vertices (hi : Function.Injective i) (hc : Continuous i)
    (e : Edge (G := G) (R := R)) :
    closedEdge E i e ∩ vertices E i = {i (E.pt e.val.1), i (E.pt e.val.2)} := by
  ext z
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, hvu⟩⟩
    have eq : E.pt v = u := hi hvu
    rcases E.avoid _ e.property.1 _ e.property.2.1 e.property.2.2 v hv (eq.symm ▸ hu)
      with rfl | rfl
    · exact Or.inl (congrArg i eq.symm)
    · exact Or.inr (congrArg i eq.symm)
  · have hL := closedEdge_isLine E i hi hc e
    rintro (rfl | rfl)
    · exact ⟨hL.left_mem, mem_image_of_mem _ e.property.1⟩
    · exact ⟨hL.right_mem, mem_image_of_mem _ e.property.2.1⟩

omit [TopologicalSpace S] [T2Space S] in
theorem openEdge_disjoint (hi : Function.Injective i) {a b : Edge (G := G) (R := R)}
    (ne : openEdge E i a ≠ openEdge E i b) :
    Disjoint (openEdge E i a) (openEdge E i b) := by
  have nd : s(a.val.1, a.val.2) ≠ s(b.val.1, b.val.2) := by
    intro e
    apply ne
    unfold openEdge closedEdge
    rcases Sym2.eq_iff.mp e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · rw [e₁, e₂]
    · rw [e₁, e₂, E.line_comm]
  apply Set.disjoint_left.mpr
  rintro _ ⟨⟨u, hu, rfl⟩, off⟩ ⟨⟨v, hv, hvu⟩, _⟩
  have eq := hi hvu
  obtain ⟨x, hx, he⟩ := E.inter _ a.property.1 _ a.property.2.1
    _ b.property.1 _ b.property.2.1 a.property.2.2 b.property.2.2 nd ⟨hu, eq ▸ hv⟩
  have hR : x ∈ R := hx.1.elim (fun h => h.symm ▸ a.property.1) (fun h => h.symm ▸ a.property.2.1)
  exact off ⟨x, hR, congrArg i he⟩

private theorem open_arc {L : Set S} {a b : S} (h : IsLineWithEnds L a b) :
    IsPathConnected (L \ {a, b}) ∧ closure (L \ {a, b}) = L := by
  obtain ⟨f, h₀, h₁⟩ := h
  let g : unitInterval → S := Subtype.val ∘ f
  have cg : Continuous g := continuous_subtype_val.comp f.continuous
  have gi : Function.Injective g := Subtype.val_injective.comp f.injective
  have left : g 0 = a := h₀
  have right : g 1 = b := h₁
  have h : g '' Ioo (0 : unitInterval) 1 = L \ {a, b} := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(f t).property, ?_⟩
      rintro (he | he)
      · exact ht.1.ne' (gi (he.trans left.symm))
      · exact ht.2.ne (gi (he.trans right.symm))
    · rintro ⟨hz, hoff⟩
      let t := f.symm ⟨z, hz⟩
      have gt : g t = z := congrArg Subtype.val (f.apply_symm_apply _)
      have t₀ : t ≠ 0 := fun e => hoff (Or.inl (gt.symm.trans (e ▸ left)))
      have t₁ : t ≠ 1 := fun e => hoff (Or.inr (gt.symm.trans (e ▸ right)))
      exact ⟨t, ⟨lt_of_le_of_ne (show (0 : unitInterval) ≤ t from unitInterval.nonneg t) t₀.symm,
        lt_of_le_of_ne (show t ≤ (1 : unitInterval) from unitInterval.le_one t) t₁⟩, gt⟩
  let p := projIcc (0 : ℝ) 1 zero_le_one
  have I : p '' Ioo (0 : ℝ) 1 = Ioo (0 : unitInterval) 1 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [show p x = ⟨x, hx.1.le, hx.2.le⟩ from projIcc_of_mem zero_le_one ⟨hx.1.le, hx.2.le⟩]
      exact hx
    · intro ht
      exact ⟨t.val, ht, projIcc_of_mem zero_le_one t.property⟩
  have pc : IsPathConnected (Ioo (0 : unitInterval) 1) :=
    I ▸ ((convex_Ioo (0 : ℝ) 1).isPathConnected (nonempty_Ioo.mpr zero_lt_one)).image continuous_projIcc
  refine ⟨h ▸ pc.image cg, ?_⟩
  have cl : closure (Ioo (0 : unitInterval) 1) = univ := by
    rw [closure_Ioo zero_ne_one]
    exact eq_univ_of_forall fun t => ⟨unitInterval.nonneg t, unitInterval.le_one t⟩
  refine (closure_minimal sdiff_subset (show IsClosed L from ?_)).antisymm ?_
  · exact (IsLineWithEnds.isCompact ⟨f, h₀, h₁⟩).isClosed
  · intro z hz
    rw [← h]
    let t := f.symm ⟨z, hz⟩
    exact image_closure_subset_closure_image cg
      ⟨t, cl.symm ▸ mem_univ _, congrArg Subtype.val (f.apply_symm_apply _)⟩

theorem openEdge_geometry (hi : Function.Injective i) (hc : Continuous i)
    (e : Edge (G := G) (R := R)) :
    IsPathConnected (openEdge E i e) ∧ closure (openEdge E i e) = closedEdge E i e := by
  have h : openEdge E i e = closedEdge E i e \ {i (E.pt e.val.1), i (E.pt e.val.2)} := by
    simp only [openEdge, ← closedEdge_inter_vertices E i hi hc e]
    ext z
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [h]
  exact open_arc (closedEdge_isLine E i hi hc e)

omit [T2Space S] in
private theorem components_of_finite_cover {U : Set S} {pieces : Set (Set S)}
    (hfinite : pieces.Finite) (cover : ⋃₀ pieces = U)
    (path : ∀ a ∈ pieces, IsPathConnected a)
    (apart : ∀ a ∈ pieces, ∀ b ∈ pieces, a ≠ b → Disjoint a b)
    (closed : ∀ a ∈ pieces, closure a ∩ U = a) : arcComponentsIn U = pieces := by
  have sub (a : Set S) (ha : a ∈ pieces) : a ⊆ U := cover ▸ subset_sUnion_of_mem ha
  have mono {A a : Set S} (hA : IsPreconnected A) (hAU : A ⊆ U) (ha : a ∈ pieces)
      {z : S} (hz : z ∈ A) (hza : z ∈ a) : A ⊆ a := by
    let other := ⋃ b ∈ pieces \ {a}, closure b
    have ho : IsClosed other := (hfinite.subset sdiff_subset).isClosed_biUnion (fun _ _ => isClosed_closure)
    have hu : A ⊆ closure a ∪ other := by
      intro x hx
      obtain ⟨b, hb, hxb⟩ := mem_sUnion.mp (cover.symm ▸ hAU hx)
      by_cases e : b = a
      · exact Or.inl (subset_closure (e ▸ hxb))
      · exact Or.inr (mem_iUnion₂.mpr ⟨b, ⟨hb, e⟩, subset_closure hxb⟩)
    intro x hx
    have hnot : x ∉ other := by
      intro hxo
      obtain ⟨y, hy, hya, hyo⟩ := isPreconnected_closed_iff.mp hA (closure a) other
        isClosed_closure ho hu ⟨z, hz, subset_closure hza⟩ ⟨x, hx, hxo⟩
      obtain ⟨b, ⟨hb, hba⟩, hyb⟩ := mem_iUnion₂.mp hyo
      have ma : y ∈ closure a ∩ U := ⟨hya, hAU hy⟩
      have mb : y ∈ closure b ∩ U := ⟨hyb, hAU hy⟩
      exact Set.disjoint_left.mp (apart b hb a ha hba) (closed b hb ▸ mb) (closed a ha ▸ ma)
    exact closed a ha ▸ ⟨(hu hx).resolve_right hnot, hAU hx⟩
  ext a
  constructor
  · rintro ⟨⟨z, hz⟩, hsub, hpath, hmax⟩
    obtain ⟨b, hb, hzb⟩ := mem_sUnion.mp (cover.symm ▸ hsub hz)
    exact hmax b (sub b hb) (path b hb) (mono hpath.isConnected.isPreconnected hsub hb hz hzb) ▸ hb
  · intro ha
    refine ⟨(path a ha).nonempty, sub a ha, path a ha, fun D hD hd haD => ?_⟩
    obtain ⟨z, hz⟩ := (path a ha).nonempty
    exact (mono hd.isConnected.isPreconnected hD ha (haD hz) hz).antisymm haD

variable [Finite V]

omit [TopologicalSpace S] [T2Space S] [Finite V] in
theorem carrier_eq : i '' E.U = vertices E i ∪ ⋃ e : Edge (G := G) (R := R), closedEdge E i e := by
  ext z
  constructor
  · rintro ⟨w, h, rfl⟩
    rcases h with ⟨x, hx, rfl⟩ | h
    · exact Or.inl ⟨x, hx, rfl⟩
    · obtain ⟨u, hu, v, hv, e, hz⟩ := by simpa only [mem_iUnion] using h
      exact Or.inr (mem_iUnion.mpr ⟨⟨(u, v), hu, hv, e⟩, ⟨w, hz, rfl⟩⟩)
  · rintro (⟨x, hx, rfl⟩ | hz)
    · exact ⟨E.pt x, Or.inl ⟨x, hx, rfl⟩, rfl⟩
    · obtain ⟨e, w, hw, rfl⟩ := mem_iUnion.mp hz
      refine ⟨w, Or.inr ?_, rfl⟩
      simp only [mem_iUnion]
      exact ⟨e.val.1, e.property.1, e.val.2, e.property.2.1, e.property.2.2, hw⟩

theorem open_edges (hi : Function.Injective i) (hc : Continuous i) :
    arcComponentsIn (i '' E.U \ vertices E i) = range (openEdge E i) := by
  apply components_of_finite_cover (finite_range _)
  · rw [carrier_eq E i]
    ext z
    simp only [sUnion_range, mem_iUnion, mem_sdiff, mem_union, openEdge]
    constructor
    · rintro ⟨e, he, off⟩
      exact ⟨Or.inr ⟨e, he⟩, off⟩
    · rintro ⟨h | ⟨e, he⟩, off⟩
      · exact (off h).elim
      · exact ⟨e, he, off⟩
  · rintro _ ⟨e, rfl⟩
    exact (openEdge_geometry E i hi hc e).1
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hn
    exact openEdge_disjoint E i hi hn
  · rintro _ ⟨e, rfl⟩
    rw [(openEdge_geometry E i hi hc e).2, carrier_eq E i]
    ext z
    simp only [mem_inter_iff, mem_sdiff, mem_union, mem_iUnion, openEdge]
    exact ⟨fun ⟨h, _, ho⟩ => ⟨h, ho⟩, fun ⟨h, ho⟩ => ⟨h, Or.inr ⟨e, h⟩, ho⟩⟩

/-- The surface drawing represents the literal points and lines of
the given plane embedding. -/
def drawing (hi : Function.Injective i) (hc : Continuous i) : Drawing S where
  U := i '' E.U
  V := vertices E i
  V_subset_U := by
    rw [carrier_eq E i]
    exact subset_union_left
  isClosed_U := by
    rw [carrier_eq E i]
    refine ((E.finite.image _).isCompact.union ?_).isClosed
    exact isCompact_iUnion fun e => (closedEdge_isLine E i hi hc e).isCompact
  finite_V := E.finite.image _
  finite_edges := by
    rw [open_edges E i hi hc]
    exact finite_range _
  edge_cond := by
    rw [open_edges E i hi hc]
    rintro _ ⟨e, rfl⟩
    rw [(openEdge_geometry E i hi hc e).2]
    exact Or.inl ⟨_, _, hi.ne (E.injOn.ne e.property.1 e.property.2.1 e.property.2.2.ne),
      closedEdge_inter_vertices E i hi hc e, closedEdge_isLine E i hi hc e⟩

omit [TopologicalSpace S] [T2Space S] [Finite V] in
def point (hi : Function.Injective i) : R ↪ S :=
  ⟨fun x => i (E.pt x.val), fun x y h => Subtype.ext (E.injOn x.property y.property (hi h))⟩

theorem range_point (hi : Function.Injective i) (hc : Continuous i) :
    range (point E i hi) = (drawing E i hi hc).toGraph.vertexSet := by
  ext z
  exact ⟨fun ⟨x, h⟩ => ⟨x.val, x.property, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩

theorem link_of_adj (hi : Function.Injective i) (hc : Continuous i)
    (x y : R) (h : G.Adj x.val y.val) :
    (drawing E i hi hc).toGraph.IsLink (openEdge E i ⟨(x.val, y.val), x.property, y.property, h⟩)
      (point E i hi x) (point E i hi y) := by
  let e : Edge (G := G) (R := R) := ⟨(x.val, y.val), x.property, y.property, h⟩
  have hm : openEdge E i e ∈ (drawing E i hi hc).E := by
    change openEdge E i e ∈ arcComponentsIn (i '' E.U \ vertices E i)
    rw [open_edges E i hi hc]
    exact mem_range_self e
  have hcap := closedEdge_inter_vertices E i hi hc e
  exact ⟨hm, ⟨x.val, x.property, rfl⟩, ⟨y.val, y.property, rfl⟩,
    (openEdge_geometry E i hi hc e).2.symm ▸ hcap⟩

theorem adj_of_link (hi : Function.Injective i) (hc : Continuous i) {e : Set S} (x y : R)
    (he : (drawing E i hi hc).toGraph.IsLink e (point E i hi x) (point E i hi y)) :
    G.Adj x.val y.val ∧ closure e = i '' E.line x.val y.val := by
  let Γ := drawing E i hi hc
  have hm : e ∈ arcComponentsIn (i '' E.U \ vertices E i) := he.edge_mem
  rw [open_edges E i hi hc] at hm
  obtain ⟨p, rfl⟩ := hm
  have cap : closure (openEdge E i p) ∩ vertices E i = {point E i hi x, point E i hi y} := he.2.2.2
  rw [(openEdge_geometry E i hi hc p).2, closedEdge_inter_vertices E i hi hc p] at cap
  have orig (z : R) (hz : point E i hi z ∈ ({point E i hi x, point E i hi y} : Set S)) :
      z.val = p.val.1 ∨ z.val = p.val.2 := by
    rw [← cap] at hz
    rcases Set.mem_insert_iff.mp hz with h | h
    · exact Or.inl (E.injOn z.property p.property.1 (hi h))
    · exact Or.inr (E.injOn z.property p.property.2.1 (hi (mem_singleton_iff.mp h)))
  have neq : x.val ≠ y.val := by
    intro e
    have eq : x = y := Subtype.ext e
    rw [eq, pair_eq_singleton] at cap
    have a := (show i (E.pt p.val.1) ∈ ({point E i hi y} : Set S) from cap ▸ mem_insert _ _)
    have b := (show i (E.pt p.val.2) ∈ ({point E i hi y} : Set S) from cap ▸ mem_insert_of_mem _ rfl)
    exact p.property.2.2.ne (E.injOn p.property.1 p.property.2.1
      (hi ((mem_singleton_iff.mp a).trans (mem_singleton_iff.mp b).symm)))
  have open_close := (openEdge_geometry E i hi hc p).2
  rcases orig x (mem_insert _ _) with xx | xx <;> rcases orig y (mem_insert_of_mem _ rfl) with yy | yy
  · exact (neq (xx.trans yy.symm)).elim
  · exact ⟨xx.symm ▸ yy.symm ▸ p.property.2.2, by rw [open_close, xx, yy]; rfl⟩
  · exact ⟨xx.symm ▸ yy.symm ▸ p.property.2.2.symm, by rw [open_close, xx, yy, E.line_comm]; rfl⟩
  · exact (neq (xx.trans yy.symm)).elim

theorem unique_link (hi : Function.Injective i) (hc : Continuous i) {a b : Set S} {u v : S}
    (ha : (drawing E i hi hc).toGraph.IsLink a u v) (hb : (drawing E i hi hc).toGraph.IsLink b u v) :
    a = b := by
  have hu := ha.left_mem
  have hv := ha.right_mem
  rw [← range_point E i hi hc] at hu hv
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨y, rfl⟩ := hv
  have same := (adj_of_link E i hi hc x y ha).2.trans (adj_of_link E i hi hc x y hb).2.symm
  have open_eq (e : Set S) (he : e ∈ (drawing E i hi hc).E) : e = closure e \ vertices E i := by
    change e ∈ arcComponentsIn (i '' E.U \ vertices E i) at he
    rw [open_edges E i hi hc] at he
    obtain ⟨p, rfl⟩ := he
    rw [(openEdge_geometry E i hi hc p).2]
    rfl
  exact (open_eq a ha.edge_mem).trans (same ▸ (open_eq b hb.edge_mem).symm)

end Paper2.SurfaceDrawingAdapter
