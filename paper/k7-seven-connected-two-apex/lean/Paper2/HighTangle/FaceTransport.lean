module

public import Paper2.HighTangle.PlanarMinor
public import GraphMinor.HP25.Embedding
import GraphMinor.Surface.Fan

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {B : SimpleGraph W}

/-- Deleting and contracting within the drawn set carries each old face
into a single new face. Any retained boundary vertex remains on its frontier. -/
theorem face_carried_by_plane_quotient (d : PlaneEmbedding G univ) (b : PlaneEmbedding B univ)
    {f : ℂ → ℂ} (hf : Continuous f) (hdraw : b.U ⊆ f '' d.U)
    (hsingle : ∀ {z w}, z ∉ d.U → f z = f w → z = w)
    {p : Set ℂ} (hp : p ∈ d.faces) :
    ∃ q ∈ b.faces, f '' p ⊆ q ∧ (f '' frontier p) ∩ b.U ⊆ frontier q := by
  obtain ⟨_, hc, haway⟩ := d.isOpen_of_mem_faces hp
  have hsub : f '' p ⊆ b.Uᶜ := by
    rintro z ⟨w, hw, rfl⟩ hz
    obtain ⟨v, hv, he⟩ := hdraw hz
    exact haway hw ((hsingle (haway hw) he.symm).symm ▸ hv)
  obtain ⟨w, hw⟩ := hc.nonempty
  have hwimg : f w ∈ f '' p := ⟨w, hw, rfl⟩
  have hwU := hsub hwimg
  let q := connectedComponentIn (univ \ b.U) (f w)
  have hq : q ∈ b.faces := ⟨f w, ⟨mem_univ _, hwU⟩, rfl⟩
  have hwq : f w ∈ q := mem_connectedComponentIn ⟨mem_univ _, hwU⟩
  have hmap : f '' p ⊆ q := b.subset_face hq (hc.isPreconnected.image f hf.continuousOn) hsub hwimg hwq
  refine ⟨q, hq, hmap, ?_⟩
  rintro z ⟨⟨v, hv, rfl⟩, hz⟩
  have hzcl := closure_mono hmap (mem_closure_image hf.continuousAt (frontier_subset_closure hv))
  exact ⟨hzcl, fun hzI => (b.isOpen_of_mem_faces hq).2.2 (interior_subset hzI) hz⟩

theorem PlaneMinor.drawn_subset_image {d : PlaneEmbedding G univ} {M : MinorModel B G}
    (P : PlaneMinor d M) : P.drawing.U ⊆ P.pointMap '' d.U := by
  rintro z (⟨u, _, rfl⟩ | hz)
  · obtain ⟨x, hx⟩ := Set.nonempty_coe_sort.1 (M.connected u).nonempty
    exact ⟨d.pt x, d.pt_mem_U (mem_univ _), (P.points u x hx).symm⟩
  · obtain ⟨u, _, hu⟩ := mem_iUnion₂.1 hz
    obtain ⟨v, _, hv⟩ := mem_iUnion₂.1 hu
    obtain ⟨e, he⟩ := mem_iUnion.1 hv
    obtain ⟨x, _, y, _, hxy, hline⟩ := P.lines u v e
    rw [hline] at he
    exact image_mono (d.line_subset_U (mem_univ _) (mem_univ _) hxy) he

theorem PlaneMinor.carries_face {d : PlaneEmbedding G univ} {M : MinorModel B G}
    (P : PlaneMinor d M) {r : Set ℂ} (hr : r ∈ d.faces) :
    ∃ q ∈ P.drawing.faces, P.pointMap '' r ⊆ q ∧
      ∀ u x, x ∈ M.bag u → d.pt x ∈ frontier r → P.drawing.pt u ∈ frontier q := by
  have hsingle {z w : ℂ} (hz : z ∉ d.U) (he : P.pointMap z = P.pointMap w) : z = w := by
    apply P.single z ?_ w he
    rintro ⟨_, x, _, y, _, e, h⟩
    exact hz (d.line_subset_U (mem_univ _) (mem_univ _) e h)
  obtain ⟨q, hq, himg, hfrontier⟩ :=
    face_carried_by_plane_quotient d P.drawing P.continuous P.drawn_subset_image (fun h he => hsingle h he) hr
  refine ⟨q, hq, himg, fun u x hx hxr => hfrontier ?_⟩
  exact ⟨⟨d.pt x, hxr, (P.points u x hx).symm⟩, P.drawing.pt_mem_U (mem_univ _)⟩

private theorem deleted_point_not_on_induced_drawing (d : PlaneEmbedding G univ) {R : Set V}
    (b : PlaneEmbedding (G.induce R) univ) (hpt : ∀ v, b.pt v = d.pt v.val)
    (hline : ∀ u v : R, (G.induce R).Adj u v → b.line u v = d.line u.val v.val)
    {a : V} (ha : a ∉ R) : d.pt a ∉ b.U := by
  rintro (⟨v, _, he⟩ | hz)
  · have hv : v.val = a := d.injOn (mem_univ _) (mem_univ _) ((hpt v).symm.trans he)
    exact ha (hv ▸ v.2)
  · obtain ⟨u, _, hu⟩ := mem_iUnion₂.1 hz
    obtain ⟨v, _, hv⟩ := mem_iUnion₂.1 hu
    obtain ⟨e, he⟩ := mem_iUnion.1 hv
    rw [hline u v e] at he
    rcases d.avoid _ (mem_univ _) _ (mem_univ _) e a (mem_univ _) he with h | h
    · exact ha (h.symm ▸ u.2)
    · exact ha (h.symm ▸ v.2)

/-- A neighbour of a deleted vertex lies on the frontier of the face in the
induced drawing that contains the deleted vertex's old position. -/
theorem face_at_deleted_vertex (d : PlaneEmbedding G univ) {R : Set V}
    (b : PlaneEmbedding (G.induce R) univ) (hpt : ∀ v, b.pt v = d.pt v.val)
    (hline : ∀ u v : R, (G.induce R).Adj u v → b.line u v = d.line u.val v.val)
    {a : V} (ha : a ∉ R) :
    ∃ p ∈ b.faces, d.pt a ∈ p ∧ ∀ v : R, G.Adj v.val a → b.pt v ∈ frontier p := by
  have haU := deleted_point_not_on_induced_drawing d b hpt hline ha
  let p := connectedComponentIn (univ \ b.U) (d.pt a)
  have hp : p ∈ b.faces := ⟨d.pt a, ⟨mem_univ _, haU⟩, rfl⟩
  have hap : d.pt a ∈ p := mem_connectedComponentIn ⟨mem_univ _, haU⟩
  refine ⟨p, hp, hap, fun v e => ?_⟩
  let L := d.line v.val a \ {d.pt v.val}
  have hL := d.isLine v.val (mem_univ _) a (mem_univ _) e
  have hs : L ⊆ b.Uᶜ := by
    rintro z ⟨hz, hne⟩ (⟨w, _, hw⟩ | hzU)
    · rw [hpt w] at hw
      rcases d.avoid _ (mem_univ _) _ (mem_univ _) e w.val (mem_univ _) (hw.symm ▸ hz) with he | he
      · exact hne (hw.symm.trans (congrArg d.pt he))
      · exact ha (he ▸ w.2)
    · obtain ⟨x, _, hx⟩ := mem_iUnion₂.1 hzU
      obtain ⟨y, _, hy⟩ := mem_iUnion₂.1 hx
      obtain ⟨f, hf⟩ := mem_iUnion.1 hy
      rw [hline x y f] at hf
      have hed : s(v.val, a) ≠ s(x.val, y.val) := by
        intro h
        rcases Sym2.eq_iff.1 h with ⟨_, he⟩ | ⟨_, he⟩
        · exact ha (he.symm ▸ y.2)
        · exact ha (he.symm ▸ x.2)
      obtain ⟨w, ⟨hw, hw'⟩, rfl⟩ := d.inter _ (mem_univ _) _ (mem_univ _) _ (mem_univ _)
        _ (mem_univ _) e f hed ⟨hz, hf⟩
      rcases hw with rfl | rfl
      · exact hne rfl
      · exact ha (hw'.elim (fun h => h.symm ▸ x.2) (fun h => h.symm ▸ y.2))
  have hLa : d.pt a ∈ L := ⟨hL.right_mem, fun h => e.ne.symm (d.injOn (mem_univ _) (mem_univ _) h)⟩
  have hmap : L ⊆ p := b.subset_face hp hL.isPreconnected_diff_left hs hLa hap
  have hvcl : d.pt v.val ∈ closure p := closure_mono
    ((show d.line v.val a \ {d.pt v.val, d.pt a} ⊆ L from fun _ hz => ⟨hz.1, fun h => hz.2 (Or.inl h)⟩).trans hmap)
    (hL.subset_closure_diff hL.left_mem)
  exact ⟨hpt v ▸ hvcl, fun h => (b.isOpen_of_mem_faces hp).2.2 (interior_subset h) (b.pt_mem_U (mem_univ _))⟩

/-- Charge at most one face per deleted vertex, containing its old point
under the contraction and covering its retained neighbours. -/
theorem PlaneMinor.cover_faces_with_deleted_points (d : PlaneEmbedding G univ) {R : Set V}
    {b : PlaneEmbedding (G.induce R) univ} (hpt : ∀ v, b.pt v = d.pt v.val)
    (hline : ∀ u v : R, (G.induce R).Adj u v → b.line u v = d.line u.val v.val)
    {M : MinorModel B (G.induce R)} (P : PlaneMinor b M) (D : Finset V)
    (hD : ∀ a ∈ D, a ∉ R) :
    ∃ F : Finset (Set ℂ), F.card ≤ D.card ∧ (F : Set (Set ℂ)) ⊆ P.drawing.faces ∧
      ∀ a ∈ D, ∃ f ∈ F, P.pointMap (d.pt a) ∈ f ∧
        ∀ u v, v ∈ M.bag u → G.Adj v.val a → P.drawing.pt u ∈ frontier f := by
  classical
  choose p hp hpoint hfrontier using fun a : D => face_at_deleted_vertex d b hpt hline (hD a.val a.2)
  choose q hq himage hcarry using fun a : D => P.carries_face (hp a)
  let F := Finset.univ.image q
  refine ⟨F, Finset.card_image_le.trans (by simp), ?_, ?_⟩
  · intro f hf
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 (show f ∈ F from hf)
    exact hq a
  · intro a ha
    let a' : D := ⟨a, ha⟩
    exact ⟨q a', Finset.mem_image.2 ⟨a', Finset.mem_univ a', rfl⟩,
      himage a' (mem_image_of_mem _ (hpoint a')),
      fun u v hv e => hcarry a' u v hv (hfrontier a' v e)⟩

/-- Charge at most one face per deleted vertex for all its neighbours
retained in a plane minor. -/
theorem PlaneMinor.cover_faces_at_deleted_vertices (d : PlaneEmbedding G univ) {R : Set V}
    {b : PlaneEmbedding (G.induce R) univ} (hpt : ∀ v, b.pt v = d.pt v.val)
    (hline : ∀ u v : R, (G.induce R).Adj u v → b.line u v = d.line u.val v.val)
    {M : MinorModel B (G.induce R)} (P : PlaneMinor b M) (D : Finset V)
    (hD : ∀ a ∈ D, a ∉ R) :
    ∃ F : Finset (Set ℂ), F.card ≤ D.card ∧ (F : Set (Set ℂ)) ⊆ P.drawing.faces ∧
      ∀ a ∈ D, ∀ u v, v ∈ M.bag u → G.Adj v.val a → ∃ f ∈ F, P.drawing.pt u ∈ frontier f := by
  obtain ⟨F, hcard, hF, hcover⟩ := P.cover_faces_with_deleted_points d hpt hline D hD
  refine ⟨F, hcard, hF, fun a ha u v hv e => ?_⟩
  obtain ⟨f, hf, _, hb⟩ := hcover a ha
  exact ⟨f, hf, hb u v hv e⟩

/-- A surjective continuous plane contraction preserving all point fibres
of a Jordan curve preserves which side is bounded. -/
theorem sides_preserved_by_plane_quotient {C D : Set ℂ} (hC : IsJordanParts C) (hD : IsJordanParts D)
    {f : ℂ → ℂ} (hf : Continuous f) (honto : Function.Surjective f)
    (himg : f '' C = D) (hsingle : ∀ x ∈ C, ∀ y, f x = f y → x = y) :
    f '' inner C = inner D ∧ f '' outer C = outer D := by
  have hout : f '' Cᶜ ⊆ Dᶜ := by
    rintro _ ⟨x, hx, rfl⟩ h
    obtain ⟨y, hy, he⟩ := himg.symm ▸ h
    exact hx ((hsingle y hy x he) ▸ hy)
  have hcover₀ : f '' Cᶜ = Dᶜ := by
    refine hout.antisymm ?_
    intro z hz
    obtain ⟨x, rfl⟩ := honto z
    exact ⟨x, fun h => hz (himg ▸ ⟨x, h, rfl⟩), rfl⟩
  have hcover : f '' inner C ∪ f '' outer C = Dᶜ := by
    rw [← image_union, hC.union_eq, hcover₀]
  have hinner : IsPreconnected (f '' inner C) := hC.isConnected_inner.isPreconnected.image f hf.continuousOn
  have houter : IsPreconnected (f '' outer C) := hC.isConnected_outer.isPreconnected.image f hf.continuousOn
  have hbound : Bornology.IsBounded (f '' inner C) :=
    (hC.isCompact_closure_inner.image hf).isBounded.subset (image_mono subset_union_left)
  have chooseSide (A : Set ℂ) (hA : IsPreconnected A) (hsub : A ⊆ Dᶜ) :
      A ⊆ inner D ∨ A ⊆ outer D :=
    IsPreconnected.subset_or_subset hD.isOpen_inner hD.isOpen_outer hD.disjoint
      (hD.union_eq.symm ▸ hsub) hA
  have hDcover : Dᶜ ⊆ f '' inner C ∪ f '' outer C := hcover.symm.subset
  rcases chooseSide _ hinner ((image_mono hC.inner_subset_compl).trans hout) with hi | hi
  · rcases chooseSide _ houter ((image_mono hC.outer_subset_compl).trans hout) with ho | ho
    · obtain ⟨z, hz⟩ := hD.isConnected_outer.nonempty
      exact (Set.disjoint_left.1 hD.disjoint
        ((hDcover (hD.outer_subset_compl hz)).elim (fun h => hi h) (fun h => ho h)) hz).elim
    · refine ⟨hi.antisymm ?_, ho.antisymm ?_⟩
      · intro z hz
        exact (hDcover (hD.inner_subset_compl hz)).resolve_right (fun h => Set.disjoint_left.1 hD.disjoint hz (ho h))
      · intro z hz
        exact (hDcover (hD.outer_subset_compl hz)).resolve_left (fun h => Set.disjoint_left.1 hD.disjoint (hi h) hz)
  · rcases chooseSide _ houter ((image_mono hC.outer_subset_compl).trans hout) with ho | ho
    · have hsub : outer D ⊆ f '' inner C := fun z hz =>
        (hDcover (hD.outer_subset_compl hz)).resolve_right (fun h => Set.disjoint_left.1 hD.disjoint (ho h) hz)
      exact (hD.not_isBounded_outer (hbound.subset hsub)).elim
    · obtain ⟨z, hz⟩ := hD.isConnected_inner.nonempty
      exact (Set.disjoint_left.1 hD.disjoint hz
        ((hDcover (hD.inner_subset_compl hz)).elim (fun h => hi h) (fun h => ho h))).elim

end Paper2.HighTangle
