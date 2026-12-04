module

public import Paper2.HighTangle.Combing
public import GraphMinor.HP25.Embedding
public import GraphMinor.Surface.SurfaceGraph

@[expose] public section

namespace Paper2.ExtGST

open Set SimpleGraph GraphMinor Surface HP25 HighTangle

variable {V : Type} {G : SimpleGraph V}

/-- The closed arcs representing the edges of the drawn part of a subgraph. -/
def compassLines {p q : ℕ} (A : RailedAnnulus G p q) (B : G.Subgraph) : Set (Set ℂ) :=
  {e | ∃ u v, B.Adj u v ∧ A.compass.Adj u v ∧ e = A.drawing.line u v}

theorem image_eq_gr {p q : ℕ} (A : RailedAnnulus G p q) (B : G.Subgraph) :
    A.image B = gr (A.drawing.pt '' (B.verts ∩ A.compass.verts)) (compassLines A B) := by
  ext z
  simp only [RailedAnnulus.image, gr, mem_union, mem_iUnion, mem_sUnion, compassLines,
    mem_ofPred_eq, exists_prop]
  constructor
  · rintro (hz | ⟨u, v, h, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨_, ⟨u, v, h.1, h.2, rfl⟩, hz⟩
  · rintro (hz | ⟨_, ⟨u, v, hb, ha, rfl⟩, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨u, v, ⟨hb, ha⟩, hz⟩

theorem image_mono {p q : ℕ} (A : RailedAnnulus G p q) {B C : G.Subgraph}
    (h : B ≤ C) : A.image B ⊆ A.image C := by
  rw [image_eq_gr, image_eq_gr]
  refine union_subset_union (Set.image_mono (inter_subset_inter_left _ h.1)) ?_
  apply sUnion_mono
  rintro e ⟨u, v, hD, hA, rfl⟩
  exact ⟨u, v, h.2 hD, hA, rfl⟩

/-- Intersections of the pictured subgraphs are their graphical intersections. -/
theorem image_inf {p q : ℕ} (A : RailedAnnulus G p q) (B C : G.Subgraph) :
    A.image (B ⊓ C) = A.image B ∩ A.image C := by
  refine subset_antisymm (subset_inter (image_mono A inf_le_left) (image_mono A inf_le_right)) ?_
  have vertex (D : G.Subgraph) {w : V} (hw : w ∈ A.compass.verts)
      (h : A.drawing.pt w ∈ A.image D) : w ∈ D.verts := by
    rw [image_eq_gr] at h
    rcases h with ⟨x, hx, he⟩ | ⟨_, ⟨u, v, hd, ha, rfl⟩, hz⟩
    · exact (A.drawing.injOn hx.2 hw he) ▸ hx.1
    · rcases A.drawing.avoid u (A.compass.edge_vert ha) v (A.compass.edge_vert ha.symm)
        ha w hw hz with rfl | rfl
      · exact D.edge_vert hd
      · exact D.edge_vert hd.symm
  have mkVertex {z : ℂ} {w : V} (hw : w ∈ A.compass.verts) (hz : A.drawing.pt w = z)
      (hb : z ∈ A.image B) (hc : z ∈ A.image C) : z ∈ A.image (B ⊓ C) :=
    Or.inl ⟨w, ⟨⟨vertex B hw (hz.symm ▸ hb), vertex C hw (hz.symm ▸ hc)⟩, hw⟩, hz⟩
  intro z hz
  have hb := hz.1
  have hc := hz.2
  rw [image_eq_gr] at hb hc ⊢
  rcases hb with ⟨w, hw, he⟩ | ⟨_, ⟨u, v, hB, hA, rfl⟩, hzu⟩
  · exact (image_eq_gr A _).subset (mkVertex hw.2 he hz.1 hz.2)
  rcases hc with ⟨w, hw, he⟩ | ⟨_, ⟨u', v', hC, hA', rfl⟩, hzu'⟩
  · exact (image_eq_gr A _).subset (mkVertex hw.2 he hz.1 hz.2)
  by_cases he : s(u, v) = s(u', v')
  · have hadj : C.Adj u v := by
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hC
      · exact hC.symm
    exact Or.inr ⟨_, ⟨u, v, ⟨hB, hadj⟩, hA, rfl⟩, hzu⟩
  · obtain ⟨w, hw, heq⟩ := A.drawing.inter u (A.compass.edge_vert hA) v
      (A.compass.edge_vert hA.symm) u' (A.compass.edge_vert hA') v'
      (A.compass.edge_vert hA'.symm) hA hA' he ⟨hzu, hzu'⟩
    have hwA : w ∈ A.compass.verts := by
      rcases hw.1 with rfl | hwv
      · exact A.compass.edge_vert hA
      · exact (mem_singleton_iff.1 hwv).symm ▸ A.compass.edge_vert hA.symm
    exact (image_eq_gr A _).subset (mkVertex hwA heq hz.1 hz.2)

theorem compassImage_isGraph [Finite V] {p q : ℕ}
    (A : RailedAnnulus G p q) (B : G.Subgraph) :
    Surface.IsGraph (A.drawing.pt '' (B.verts ∩ A.compass.verts)) (compassLines A B) := by
  classical
  refine ⟨(toFinite _).image _, ?_, ?_, ?_⟩
  · let f : V × V → Set ℂ := fun x => A.drawing.line x.1 x.2
    refine (finite_range f).subset ?_
    rintro _ ⟨u, v, _, _, rfl⟩
    exact mem_range_self (f := f) (u, v)
  · rintro _ ⟨u, v, hb, ha, rfl⟩
    have hu := A.compass.edge_vert ha
    have hv := A.compass.edge_vert ha.symm
    have hline := A.drawing.isLine u hu v hv ha
    refine ⟨_, _, (A.drawing.injOn.ne hu hv) (A.compass.adj_sub ha).ne, hline, ?_⟩
    ext z
    constructor
    · rintro ⟨hz, w, hw, rfl⟩
      obtain rfl | rfl := A.drawing.avoid u hu v hv ha w hw.2 hz
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ rfl
    · rintro (rfl | hz)
      · exact ⟨hline.left_mem, mem_image_of_mem _ ⟨B.edge_vert hb, hu⟩⟩
      · obtain rfl := mem_singleton_iff.1 hz
        exact ⟨hline.right_mem, mem_image_of_mem _ ⟨B.edge_vert hb.symm, hv⟩⟩
  · rintro _ ⟨u, v, hb, ha, rfl⟩ _ ⟨u', v', _, ha', rfl⟩ hne
    have he : s(u, v) ≠ s(u', v') := by
      intro h
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact hne (A.drawing.line_comm ..)
    intro z hz
    obtain ⟨w, hw, rfl⟩ := A.drawing.inter u (A.compass.edge_vert ha) v
      (A.compass.edge_vert ha.symm) u' (A.compass.edge_vert ha')
      v' (A.compass.edge_vert ha'.symm) ha ha' he hz
    rcases hw.1 with rfl | hw
    · exact mem_image_of_mem _ ⟨B.edge_vert hb, A.compass.edge_vert ha⟩
    · obtain rfl := mem_singleton_iff.1 hw
      exact mem_image_of_mem _ ⟨B.edge_vert hb.symm, A.compass.edge_vert ha.symm⟩

private theorem walk_pair_adj {a b : V} (W : G.Walk a b) {u v : V}
    (h : (u, v) ∈ W.support.zip W.support.tail) : W.toSubgraph.Adj u v := by
  obtain ⟨j, hj, hu, hv⟩ := mem_zip_tail_iff.1 h
  have hj' : j < W.length := by simpa [Walk.length_support] using hj
  rw [← W.getVert_eq_support_getElem hj'.le] at hu
  rw [← W.getVert_eq_support_getElem (Nat.succ_le_of_lt hj')] at hv
  exact hu ▸ hv ▸ W.toSubgraph_adj_getVert hj'

/-- A nontrivial walk wholly in the compass has the same image whether
read from its underlying subgraph or from its vertex list. -/
theorem image_walk_eq_pathImage {p q : ℕ} (A : RailedAnnulus G p q) {a b : V}
    (W : G.Walk a b) (hW : W.toSubgraph ≤ A.compass) (hlen : 0 < W.length) :
    A.image W.toSubgraph = A.drawing.pathImage W.support := by
  have line_mem {j : ℕ} (hj : j < W.length) :
      A.drawing.line (W.getVert j) (W.getVert (j + 1)) ⊆ A.drawing.pathImage W.support := by
    have hj' : j + 1 < W.support.length := by simpa [Walk.length_support] using hj
    have hp := mem_zip_tail_iff.2 ⟨j, hj',
      (W.getVert_eq_support_getElem hj.le).symm,
      (W.getVert_eq_support_getElem (Nat.succ_le_of_lt hj)).symm⟩
    exact fun _ hz => mem_iUnion₂.2 ⟨_, hp, hz⟩
  have hline {u v : V} (h : W.toSubgraph.Adj u v) :
      A.drawing.line u v ⊆ A.drawing.pathImage W.support := by
    obtain ⟨j, hj, he⟩ := W.mk_mem_edges_iff_exists.1 (W.adj_toSubgraph_iff_mem_edges.1 h)
    rcases Sym2.eq_iff.1 he with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simpa only [hu, hv] using line_mem hj
    · rw [A.drawing.line_comm u v]
      simpa only [hu, hv] using line_mem hj
  refine subset_antisymm ?_ ?_
  · rintro z (⟨u, hu, rfl⟩ | hz)
    · obtain ⟨j, hj, he⟩ := List.getElem_of_mem (W.mem_verts_toSubgraph.1 hu.1)
      have hj' : j ≤ W.length := by rw [Walk.length_support] at hj; omega
      have he' : W.getVert j = u := (W.getVert_eq_support_getElem hj').trans he
      have onLine {m : ℕ} (hm : m < W.length) :=
        A.drawing.isLine _ (hW.1 (W.mem_verts_toSubgraph.2 (W.getVert_mem_support m))) _
          (hW.1 (W.mem_verts_toSubgraph.2 (W.getVert_mem_support (m + 1))))
          (hW.2 (W.toSubgraph_adj_getVert hm))
      by_cases hjl : j < W.length
      · exact line_mem hjl (he' ▸ (onLine hjl).left_mem)
      · have hjp : j - 1 < W.length := by omega
        have hjp' : j - 1 + 1 = j := by omega
        exact line_mem hjp (he' ▸ hjp' ▸ (onLine hjp).right_mem)
    · obtain ⟨u, hz⟩ := mem_iUnion.1 hz
      obtain ⟨v, hz⟩ := mem_iUnion.1 hz
      obtain ⟨hh, hz⟩ := mem_iUnion.1 hz
      exact hline hh.1 hz
  · intro z hz
    obtain ⟨⟨u, v⟩, hh, hz⟩ := mem_iUnion₂.1 hz
    have hadj := walk_pair_adj W hh
    exact Or.inr (mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨v, mem_iUnion.2 ⟨⟨hadj, hW.2 hadj⟩, hz⟩⟩⟩)

private theorem walk_cycle_pairs {u : V} (W : G.Walk u u) (h : W.IsCycle) :
    W.support.dropLast.zip (W.support.dropLast.rotate 1) = W.support.zip W.support.tail := by
  have hs : W.support.dropLast ≠ [] := by
    intro hs
    have hn : W.support.dropLast.length = 0 := by rw [hs]; rfl
    rw [List.length_dropLast, Walk.length_support, Nat.add_sub_cancel] at hn
    have hlen := h.three_le_length
    omega
  obtain ⟨xs, hxs⟩ : ∃ xs, W.support.dropLast = u :: xs := by
    cases hcs : W.support.dropLast with
    | nil => exact (hs hcs).elim
    | cons x xs =>
      have hx : x = u := by
        have heq : x :: xs ++ [u] = W.support := by
          simpa only [hcs] using W.dropLast_support_concat
        have hh := congrArg List.head? heq
        have wh : W.support.head? = some u := by cases W <;> rfl
        simpa [wh] using hh
      exact ⟨xs, hx ▸ rfl⟩
  rw [hxs, zip_rotate_one_cons]
  rw [← hxs, W.dropLast_support_concat]

/-- The ring's subgraph image agrees with the Jordan curve used in
the nesting and middle belt definitions. -/
theorem ring_image_eq_cycleImage {p q : ℕ} (A : RailedAnnulus G p q) (i : Fin p) :
    A.image (A.ring i).toSubgraph = A.drawing.cycleImage (A.ring i).support.dropLast := by
  have hpos : 0 < (A.ring i).length := by
    have := (A.ring_cycle i).three_le_length
    omega
  rw [image_walk_eq_pathImage A (A.ring i) (A.ring_embedded i) hpos]
  simp only [PlaneEmbedding.pathImage, PlaneEmbedding.cycleImage,
    walk_cycle_pairs (A.ring i) (A.ring_cycle i)]

/-- Ring images are Jordan curves for the supplied plane embedding. -/
theorem ring_image_jordan {p q : ℕ} (A : RailedAnnulus G p q) (i : Fin p) :
    IsOArc (A.drawing.cycleImage (A.ring i).support.dropLast) := by
  let W := A.ring i
  have hW : W.IsCycle := A.ring_cycle i
  have hEmbedding := A.ring_embedded i
  apply A.drawing.isOArc_cycleImage
  · refine ⟨?_, hW.nodup_dropLast_support, ?_⟩
    · simpa [Walk.length_support] using hW.three_le_length
    · rintro ⟨a, b⟩ hab
      rw [show (A.ring i) = W from rfl, walk_cycle_pairs W hW] at hab
      exact hEmbedding.2 (walk_pair_adj W hab)
  · intro v hv
    exact hEmbedding.1 (W.mem_verts_toSubgraph.2 (List.dropLast_subset _ hv))

theorem rail_meets_ring {p q : ℕ} (A : RailedAnnulus G p q) (i : Fin p) (j : Fin q) :
    (A.image (A.rail j).toSubgraph ∩ A.drawing.cycleImage (A.ring i).support.dropLast).Nonempty := by
  obtain ⟨a, b, W, _, hW⟩ := A.segment i j
  rw [← ring_image_eq_cycleImage, inter_comm, ← image_inf, ← hW]
  have ha : a ∈ W.toSubgraph.verts := W.start_mem_verts_toSubgraph
  have hcap : a ∈ ((A.ring i).toSubgraph ⊓ (A.rail j).toSubgraph).verts := hW ▸ ha
  have ha' : a ∈ A.compass.verts := (A.ring_embedded i).1 hcap.1
  exact ⟨A.drawing.pt a, Or.inl (mem_image_of_mem _ ⟨ha, ha'⟩)⟩

private theorem rail_not_nil {p q : ℕ} (A : RailedAnnulus G p q) (j : Fin q) :
    ¬ (A.rail j).Nil := by
  let i₀ : Fin p := ⟨0, by have := A.rings_ge; omega⟩
  let i₁ : Fin p := ⟨1, by have := A.rings_ge; omega⟩
  intro hn
  have hs := Walk.nil_iff_support_eq.1 hn
  have hmem (i : Fin p) : A.start j ∈ (A.ring i).toSubgraph.verts := by
    obtain ⟨a, b, W, _, hW⟩ := A.segment i j
    have hcap : a ∈ ((A.ring i).toSubgraph ⊓ (A.rail j).toSubgraph).verts :=
      hW ▸ W.start_mem_verts_toSubgraph
    have ha := (A.rail j).mem_verts_toSubgraph.1 hcap.2
    have he : a = A.start j := by simpa [hs] using ha
    exact he ▸ hcap.1
  have hne : i₀ ≠ i₁ := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  exact disjoint_left.1 (A.ring_disjoint hne) (hmem i₀) (hmem i₁)

/-- A nontrivial embedded path is drawn as an arc. -/
theorem image_path_line {p q : ℕ} (A : RailedAnnulus G p q) {a b : V} (W : G.Walk a b)
    (hW : W.toSubgraph ≤ A.compass) (hPath : W.IsPath) (hn : ¬ W.Nil) :
    IsLineWithEnds (A.image W.toSubgraph) (A.drawing.pt a) (A.drawing.pt b) := by
  have hp : IsPathList A.compass.spanningCoe A.compass.verts W.support := by
    refine ⟨hPath.support_nodup, isChain_iff_zip.2 ?_, ?_⟩
    · rintro ⟨u, v⟩ h
      exact hW.2 (walk_pair_adj W h)
    · intro u hu
      exact hW.1 (W.mem_verts_toSubgraph.2 hu)
  have htail : W.support.tail ≠ [] := List.ne_nil_of_mem (W.end_mem_tail_support hn)
  have hc := W.cons_tail_support
  have hlast : W.support.tail.getLast htail = b := by
    rw [List.getLast_tail, Walk.getLast_support]
  have hp' : IsPathList A.compass.spanningCoe A.compass.verts (a :: W.support.tail) := hc.symm ▸ hp
  rw [image_walk_eq_pathImage A W hW (Walk.not_nil_iff_lt_length.1 hn), ← hc]
  simpa only [hlast] using A.drawing.isLine_pathImage htail hp'

/-- A rail is a drawn arc between its two endpoint images. -/
theorem rail_image_line {p q : ℕ} (A : RailedAnnulus G p q) (j : Fin q) :
    IsLineWithEnds (A.image (A.rail j).toSubgraph)
      (A.drawing.pt (A.start j)) (A.drawing.pt (A.finish j)) :=
  image_path_line A (A.rail j) (A.rail_embedded j) (A.rail_path j) (rail_not_nil A j)

/-- The contact of one rail with one ring is connected, including when
their common path is a single vertex. -/
theorem rail_ring_contact_preconnected {p q : ℕ} (A : RailedAnnulus G p q) (i : Fin p) (j : Fin q) :
    IsPreconnected
      (A.image (A.rail j).toSubgraph ∩ A.drawing.cycleImage (A.ring i).support.dropLast) := by
  obtain ⟨a, b, W, hPath, hW⟩ := A.segment i j
  have hSub : W.toSubgraph ≤ A.compass := hW.symm ▸ inf_le_left.trans (A.ring_embedded i)
  rw [← ring_image_eq_cycleImage, inter_comm, ← image_inf, ← hW]
  cases W with
  | nil =>
    have ha := hSub.1 ((Walk.nil : G.Walk a a).start_mem_verts_toSubgraph)
    have he : A.image (Walk.nil : G.Walk a a).toSubgraph = {A.drawing.pt a} := by
      ext z
      simp [RailedAnnulus.image, Walk.toSubgraph, ha]
    rw [he]
    exact isPreconnected_singleton
  | cons h w =>
    obtain ⟨f, hf, heq, _, _⟩ := (image_path_line A _ hSub hPath (by simp)).exists_arc
    exact heq ▸ isPreconnected_range hf.1

end Paper2.ExtGST
