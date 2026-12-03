module

public import Paper2.HighTangle.MixedSupportFourRoots
public import Paper2.HighTangle.MixedSupportReservations
public import Paper2.HighTangle.TorsoExceptionalAnchors
public import Paper2.HighTangle.TorsoMarkExpansion
public import Paper2.HighTangle.TorsoTreewidthMarks
import GraphMinor.Surface.InvarianceOfDomain
import GraphMinor.Surface.SurfaceGraph

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph Topology

variable {V X W : Type} {G : SimpleGraph V}

private noncomputable def mixedSupports [Finite X] (F : SimpleGraph X) (good : X → Prop)
    (sees : V → X → Prop) (L : Finset V) : Finset (Finset X) :=
  (Set.toFinite {S : Finset X | (F.induce (S : Set X)).Connected ∧ S.card ≤ 2 ∧
    (∀ x ∈ S, good x) ∧ ∀ a ∈ L, ∃ x ∈ S, sees a x}).toFinset

private theorem mem_mixedSupports [Finite X] {F : SimpleGraph X} {good : X → Prop}
    {sees : V → X → Prop} {L : Finset V} {S : Finset X} : S ∈ mixedSupports F good sees L ↔
    (F.induce (S : Set X)).Connected ∧ S.card ≤ 2 ∧
      (∀ x ∈ S, good x) ∧ ∀ a ∈ L, ∃ x ∈ S, sees a x :=
  Set.Finite.mem_toFinset _

private theorem degree_of_induce_at_retained_vertex [Finite X] {F : SimpleGraph X} {R : Set X}
    (v : R) (h : F.neighborSet v.val ⊆ R) : degree (F.induce R) v = degree F v.val := by
  unfold Paper2.degree
  have he : Subtype.val '' (F.induce R).neighborSet v = F.neighborSet v.val := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact hw
    · intro w hw
      exact ⟨⟨w, h hw⟩, hw, rfl⟩
  rw [← he, ncard_image_of_injective _ Subtype.val_injective]

private theorem incident_line_of_retained_vertex {F : SimpleGraph X} {marks : Set X}
    (B : AnchoredTorso F marks) {d : PlaneEmbedding F univ} (P : PlaneMinor d B.model)
    (v w : B.Vertex) (h : F.neighborSet (B.anchor v) ⊆ range B.anchor) (e : B.graph.Adj v w) :
    P.drawing.line v w = P.pointMap '' d.line (B.anchor v) (B.anchor w) := by
  obtain ⟨x, hx, y, hy, exy, he⟩ := P.lines v w e
  have hx' : x = B.anchor v := show x ∈ ({B.anchor v} : Set X) from
    B.singleton_of_retained_neighbours v h ▸ hx
  subst x
  obtain ⟨w', hw'⟩ := h exy
  have hw : w' = w := by
    by_contra hn
    exact Set.disjoint_left.1 (B.model.disjoint hn) (B.anchored w') (hw'.symm ▸ hy)
  subst w'
  exact hw' ▸ he

private theorem open_embedding_off_contracted_bag_edges [Finite X] {F : SimpleGraph X}
    {H : SimpleGraph W} {M : MinorModel H F} {d : PlaneEmbedding F univ} (P : PlaneMinor d M) :
    IsOpenEmbedding (fun z : ↥(drawnBagEdges d M)ᶜ => P.pointMap z.val) := by
  let I := {uv : X × X // F.Adj uv.1 uv.2 ∧ ∃ w, uv.1 ∈ M.bag w ∧ uv.2 ∈ M.bag w}
  have hEq : drawnBagEdges d M = ⋃ uv : I, d.line uv.val.1 uv.val.2 := by
    ext z
    constructor
    · rintro ⟨w, u, hu, v, hv, huv, hz⟩
      exact mem_iUnion.2 ⟨⟨(u, v), huv, w, hu, hv⟩, hz⟩
    · intro hz
      obtain ⟨⟨⟨u, v⟩, e, w, hu, hv⟩, h⟩ := mem_iUnion.1 hz
      exact ⟨w, u, hu, v, hv, e, h⟩
  have hO : IsOpen (drawnBagEdges d M)ᶜ := by
    rw [hEq]
    exact (isCompact_iUnion (fun uv : I => (d.isLine uv.val.1 (mem_univ _) uv.val.2 (mem_univ _)
      uv.2.1).isCompact)).isClosed.isOpen_compl
  refine .of_continuous_injective_isOpenMap (P.continuous.comp continuous_subtype_val)
    (fun x y h => Subtype.ext (P.single x.val x.2 y.val h)) ?_
  intro S hS
  have hImage : IsOpen (Subtype.val '' S) := hO.isOpenEmbedding_subtypeVal.isOpenMap _ hS
  rw [show (fun z : ↥(drawnBagEdges d M)ᶜ => P.pointMap z.val) '' S =
    P.pointMap '' (Subtype.val '' S) by rw [image_image]]
  exact isOpen_image_of_injOn hImage P.continuous.continuousOn (fun x hx y hy he =>
    P.single x (by obtain ⟨u, _, rfl⟩ := hx; exact u.2) y he)

private theorem retained_anchor_off_contracted_bag_edges {F : SimpleGraph X} {marks : Set X}
    (B : AnchoredTorso F marks) (d : PlaneEmbedding F univ) (v : B.Vertex)
    (hv : F.neighborSet (B.anchor v) ⊆ range B.anchor) :
    d.pt (B.anchor v) ∉ drawnBagEdges d B.model := by
  rintro ⟨w, x, hx, y, hy, e, hz⟩
  have singleton : B.model.bag v = {B.anchor v} := B.singleton_of_retained_neighbours v hv
  have owner {z : X} (h : z = B.anchor v) (hz' : z ∈ B.model.bag w) : w = v := by
    by_contra hn
    exact Set.disjoint_left.1 (B.model.disjoint hn) hz' (h.symm ▸ B.anchored v)
  have he := d.avoid x (mem_univ _) y (mem_univ _) e (B.anchor v) (mem_univ _) hz
  have hw : w = v := he.elim (fun h => owner h.symm hx) (fun h => owner h.symm hy)
  subst w
  exact e.ne ((show x ∈ ({B.anchor v} : Set X) from singleton ▸ hx).trans
    (show y ∈ ({B.anchor v} : Set X) from singleton ▸ hy).symm)

/-- The anchored plane torso with the mixed facial cover of Lemma 4.5. -/
theorem exists_plane_torso_with_mixed_facial_cover [Finite V] (st : ST1993_1_4) (fmw : FMW2013_9)
    (hc : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (X : Set V) (d : PlaneEmbedding (G.induce X) univ) (A T : Finset V)
    (hA : Disjoint (A : Set V) X)
    (houtside : ∀ x : X, ∀ y ∉ X ∪ (A : Set V), G.Adj x.val y → x.val ∈ T)
    (K : Set X) (H : SimpleGraph K) (hH : H ≤ (G.induce X).induce K) (n : ℕ)
    (hn : T.card + 3 < n)
    (htw : (n : ℤ) + (6 * A.card.choose 3 + 12 * A.card.choose 4 : ℕ) ≤ Treewidth H) :
    let s := A.card.choose 3
    let q := A.card.choose 4
    let r := 6 * s + 12 * q
    let e := 4 * T.card + 97 * q + 60 * r + 291 * 2 ^ (A.card + T.card + r)
    ∃ (R : Finset X) (marks : Set (↥((R : Set X)ᶜ)))
        (B : AnchoredTorso (delete (G.induce X) (R : Set X)) marks)
        (P : PlaneMinor (induced_plane_drawing d ((R : Set X)ᶜ)) B.model)
        (E : Finset B.Vertex) (faces : Finset (Set ℂ)),
      let a (v : B.Vertex) := (B.anchor v).val
      let labels (v : B.Vertex) := {y ∈ (A : Set V) | G.Adj y (a v).val}
      R.card ≤ r ∧ n + 1 ≤ (range B.anchor ∩ Subtype.val ⁻¹' K).ncard ∧
      E.card ≤ 4 * e + 60 * T.card + 4 * 61 * q ∧
      (faces : Set (Set ℂ)) ⊆ P.drawing.faces ∧ faces.card ≤ 6 * 60 * s ∧
      IsOpenEmbedding (fun z : ↥(drawnBagEdges (induced_plane_drawing d ((R : Set X)ᶜ)) B.model)ᶜ =>
        P.pointMap z.val) ∧
      (∀ v ∉ E, a '' B.graph.neighborSet v = (G.induce X).neighborSet (a v) ∧
        (labels v).ncard ≤ 3 ∧
        d.pt (a v) ∉ drawnBagEdges (induced_plane_drawing d ((R : Set X)ᶜ)) B.model ∧
        P.drawing.pt v = P.pointMap (d.pt (a v)) ∧
        (∀ w, B.graph.Adj v w →
          P.drawing.line v w = P.pointMap '' d.line (a v) (a w)) ∧
        (∀ u w, B.graph.Adj v u → B.graph.Adj u w → B.graph.Adj v w →
          ∃ f ∈ P.drawing.faces, frontier f = P.drawing.cycleImage [v, u, w])) ∧
      (∀ v ∉ E, degree (G.induce X) (a v) ≤ 60 → 3 ≤ (labels v).ncard →
        ∃ f ∈ faces, P.drawing.pt v ∈ frontier f) ∧
      (∀ v ∉ E, ∀ w ∉ E, B.graph.Adj v w → degree (G.induce X) (a v) ≤ 60 →
        degree (G.induce X) (a w) ≤ 60 → 3 ≤ (labels v ∪ labels w).ncard →
        ∃ f ∈ faces, P.drawing.pt v ∈ frontier f ∨ P.drawing.pt w ∈ frontier f) := by
  classical
  dsimp only
  let F := G.induce X
  let s := A.card.choose 3
  let q := A.card.choose 4
  let r := 6 * s + 12 * q
  let e := 4 * T.card + 97 * q + 60 * r + 291 * 2 ^ (A.card + T.card + r)
  let triples := A.powersetCard 3
  let supp := mixedSupports F (fun x => x.val ∉ T ∧ degree F x ≤ 60) (fun y x => G.Adj y x.val)
  obtain ⟨R₀, hR₀, res⟩ := reserve_disjoint_mixed_supports triples supp (fun _ => 2) (by
    intro L _ S hS
    have hh := mem_mixedSupports.1 hS
    obtain ⟨x⟩ := hh.1.nonempty
    exact ⟨⟨x.val, x.2⟩, hh.2.1⟩)
  let R := R₀.filter (fun x => degree F x ≤ 60)
  have hRdeg (x : X) (hx : x ∈ R) : degree F x ≤ 60 := (Finset.mem_filter.1 hx).2
  have hR : R.card ≤ r := by
    have hh : R.card ≤ 4 * s := by
      change R.card ≤ 4 * A.card.choose 3
      rw [← Finset.card_powersetCard 3 A]
      exact (Finset.card_le_card (Finset.filter_subset (fun x => degree F x ≤ 60) R₀)).trans (by
        simpa [triples, Nat.mul_comm] using hR₀)
    dsimp only [r]
    omega
  have reserved (L : Finset V) (hL : L ∈ triples) (S : Finset X) (hS : S ∈ supp L)
      (hdis : Disjoint S R) : ∃ g : Fin 2 ↪ Finset X,
      (∀ i, g i ∈ supp L ∧ g i ⊆ R) ∧ Pairwise (fun i j => Disjoint (g i) (g j)) := by
    have dis₀ : Disjoint S R₀ := Finset.disjoint_left.2 fun x hx hx₀ =>
      Finset.disjoint_left.1 hdis hx (Finset.mem_filter.2 ⟨hx₀, ((mem_mixedSupports.1 hS).2.2.1 x hx).2⟩)
    obtain ⟨g, hG, hdisG⟩ := res L hL S hS dis₀
    refine ⟨g, fun i => ⟨(hG i).1, ?_⟩, hdisG⟩
    intro x hx
    exact Finset.mem_filter.2 ⟨(hG i).2 hx, ((mem_mixedSupports.1 (hG i).1).2.2.1 x hx).2⟩
  have hRnat : (R : Set X).ncard ≤ r := by simpa using hR
  obtain ⟨L, hL, hcount, ⟨B⟩⟩ := exists_anchored_torso_retaining_treewidth_marks (G := F)
    st K (R : Set X) H hH n r (by omega) hRnat htw
  let _ : Finite B.Vertex := B.finite
  let U : Set X := (R : Set X)ᶜ
  let inc : F.induce U ↪g G := (Embedding.induce U).trans (Embedding.induce X)
  let a : B.Vertex ↪ X := B.anchor.trans (Function.Embedding.subtype U)
  let tar : B.Vertex → V := inc ∘ B.anchor
  let Rext := R.image Subtype.val
  have hRext : Rext.card = R.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hbig : n + 1 ≤ (range B.anchor ∩ (Subtype.val ⁻¹' K : Set U)).ncard :=
    hcount.trans (ncard_le_ncard fun _ hx => ⟨B.retainsMarks hx, hL hx⟩)
  have hlarge : 4 ≤ (range tar \ (T : Set V)).ncard := by
    have hcard := ncard_le_ncard_sdiff_add_ncard (range tar) (T : Set V)
    have hr : (range tar).ncard = (range B.anchor).ncard := by
      rw [show range tar = inc '' range B.anchor by rw [← range_comp],
        ncard_image_of_injective _ inc.injective]
    have hb := hbig.trans (ncard_le_ncard inter_subset_left)
    rw [hr, ncard_coe_finset] at hcard
    omega
  have hOut (x : U) (y : V) (hy : y ∉ range inc ∪ ((A : Set V) ∪ Rext)) (exy : G.Adj (inc x) y) :
      inc x ∈ T := by
    apply houtside x.val y _ exy
    rintro (hyX | hyA)
    · let z : X := ⟨y, hyX⟩
      by_cases hz : z ∈ R
      · exact hy (Or.inr (Or.inr (Finset.mem_image.2 ⟨z, hz, rfl⟩)))
      · exact hy (Or.inl ⟨⟨z, hz⟩, rfl⟩)
    · exact hy (Or.inr (Or.inl hyA))
  have hNbrR : {x ∈ range inc | ∃ y ∈ Rext, G.Adj x y}.ncard ≤ 60 * r := by
    let nbr (v : X) := (Set.toFinite (F.neighborSet v)).toFinset
    let C := R.biUnion nbr
    have hSub : {x ∈ range inc | ∃ y ∈ Rext, G.Adj x y} ⊆ Subtype.val '' (C : Set X) := by
      rintro x ⟨⟨z, rfl⟩, y, hy, hxy⟩
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
      exact ⟨z.val, Finset.mem_biUnion.2 ⟨y', hy', (Set.toFinite _).mem_toFinset.2 hxy.symm⟩, rfl⟩
    apply (ncard_le_ncard hSub).trans
    rw [ncard_image_of_injective _ Subtype.val_injective, ncard_coe_finset]
    calc
      C.card ≤ ∑ v ∈ R, (nbr v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ R, 60 := Finset.sum_le_sum (fun v hv =>
        (ncard_eq_toFinset_card (F.neighborSet v)).symm.le.trans (hRdeg v hv))
      _ = 60 * R.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hR
  obtain ⟨E₀, hE₀, hGood₀⟩ := B.exists_bounded_exceptional_anchors_with_reservation inc hc hfree
    A T Rext (60 * r) hOut hNbrR hlarge
  have hE₀' : E₀.card ≤ e := by
    have hh := (ncard_union_le ((A : Set V) ∪ Rext) T)
    have hh' := ncard_union_le (A : Set V) Rext
    rw [ncard_coe_finset, ncard_coe_finset, hRext] at hh'
    rw [ncard_coe_finset] at hh
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (((A : Set V) ∪ Rext) ∪ T).ncard ≤ A.card + T.card + r by omega)
    dsimp only [e, q]
    omega
  obtain ⟨E, hEsub, hE, hreg⟩ := exists_marks_avoiding_degree_three_neighbours E₀ (B := B.graph)
    (fun v hv => by obtain ⟨_, _, _, h₇, h₃⟩ := hGood₀ v hv; omega)
  obtain ⟨P⟩ := planar_minor_transport (induced_plane_drawing d U) B.model
  let labs (v : B.Vertex) := {y ∈ (A : Set V) | G.Adj y (a v).val}
  have good₀ {v : B.Vertex} (hv : v ∉ E) := hGood₀ v (fun h => hv (hEsub h))
  have keepU {v : B.Vertex} (hv : v ∉ E) : F.neighborSet (a v) ⊆ U := by
    intro x hx hnR
    exact (good₀ hv).2.2.1 x.val (Finset.mem_image.2 ⟨x, hnR, rfl⟩) hx
  have degEq {v : B.Vertex} (hv : v ∉ E) : degree B.graph v = degree F (a v) := by
    change degree B.graph v = degree F (B.anchor v).val
    rw [← degree_of_induce_at_retained_vertex (B.anchor v) (keepU hv)]
    unfold Paper2.degree
    change (B.graph.neighborSet v).ncard = ((delete F (R : Set X)).neighborSet (B.anchor v)).ncard
    rw [← B.neighbourhood_of_retained_neighbours v (good₀ hv).1, ncard_image_of_injective _ B.anchor.injective]
  have extNbr {v : B.Vertex} (hv : v ∉ E) : a '' B.graph.neighborSet v = F.neighborSet (a v) := by
    rw [show a '' B.graph.neighborSet v = Subtype.val '' (B.anchor '' B.graph.neighborSet v) by rw [image_image]; rfl,
      B.neighbourhood_of_retained_neighbours v (good₀ hv).1]
    refine Subset.antisymm (by rintro _ ⟨w, hw, rfl⟩; exact hw) ?_
    exact fun w hw => ⟨⟨w, keepU hv hw⟩, hw, rfl⟩
  have hT {v : B.Vertex} (hv : v ∉ E) : (a v).val ∉ T := (good₀ hv).2.1
  let candidate := mixedSupports B.graph (fun v => v ∉ E ∧ degree F (a v) ≤ 60)
    (fun y v => G.Adj y (a v).val)
  let M := B.model.comp (MinorModel.ofHom inc.toHom inc.injective)
  have hAnchor (v : B.Vertex) : tar v ∈ M.bag v := ⟨B.anchor v, B.anchored v, rfl⟩
  have actual {u v : B.Vertex} (hu : u ∉ E) (euv : B.graph.Adj u v) : F.Adj (a u) (a v) :=
    show a v ∈ F.neighborSet (a u) from extNbr hu ▸ ⟨v, euv, rfl⟩
  have original (L : Finset V) (S : Finset B.Vertex) (hS : S ∈ candidate L) : S.map a ∈ supp L := by
    obtain ⟨hcS, hsS, hgS, hlS⟩ := mem_mixedSupports.1 hS
    let f : B.graph.induce (S : Set B.Vertex) →g F.induce (S.map a : Set X) :=
      ⟨fun v => ⟨a v, Finset.mem_map.2 ⟨v.val, v.2, rfl⟩⟩,
        fun {_ _} e => actual (hgS _ (Subtype.property _)).1 e⟩
    refine mem_mixedSupports.2 ⟨hcS.map f ?_, by simpa using hsS, ?_, ?_⟩
    · rintro ⟨v, hv⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
      exact ⟨⟨u, hu⟩, rfl⟩
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hx
      exact ⟨hT (hgS v hv).1, (hgS v hv).2⟩
    · intro y hy
      obtain ⟨v, hv, h⟩ := hlS y hy
      exact ⟨a v, Finset.mem_map.2 ⟨v, hv, rfl⟩, h⟩
  have localCover (L : Finset V) (hL' : L ∈ triples) :
      ∃ Q : Finset (Set ℂ), (Q : Set (Set ℂ)) ⊆ P.drawing.faces ∧ Q.card ≤ 6 * 60 ∧
        ∀ S ∈ candidate L, ∃ f ∈ Q, ∃ v ∈ S, P.drawing.pt v ∈ frontier f := by
    by_cases hs : (candidate L).Nonempty
    · obtain ⟨S, hS⟩ := hs
      have hdis : Disjoint (S.map a) R := Finset.disjoint_left.2 fun x hx hxR => by
        obtain ⟨v, _, rfl⟩ := Finset.mem_map.1 hx
        exact (B.anchor v).2 hxR
      obtain ⟨hh, hRes, hResDis⟩ := reserved L hL' (S.map a) (original L S hS) hdis
      have hLcard := (Finset.mem_powersetCard.1 hL').2
      let number : Fin 3 ≃ L := (Fintype.equivFinOfCardEq (by simpa using hLcard)).symm
      let root : Fin 3 ↪ V := number.toEmbedding.trans (Function.Embedding.subtype _)
      have hroot (i : Fin 3) : root i ∈ L := (number i).2
      have hrootOutside (i : Fin 3) : root i ∉ X := fun h =>
        Set.disjoint_left.1 hA ((Finset.mem_powersetCard.1 hL').1 (hroot i)) h
      let RR (i : Fin 2) : Set V := Subtype.val '' (hh i : Set X)
      have inside (i : Fin 2) {x : V} (hx : x ∈ RR i) : x ∈ X := by
        obtain ⟨v, _, rfl⟩ := hx
        exact v.2
      have connected (i : Fin 2) : (G.induce (RR i)).Connected := by
        let f : F.induce (hh i : Set X) →g G.induce (RR i) :=
          ⟨fun x => ⟨x.val.val, x.val, x.2, rfl⟩, fun e => e⟩
        exact (mem_mixedSupports.1 (hRes i).1).1.map f (by
          rintro ⟨_, x, hx, rfl⟩
          exact ⟨⟨x, hx⟩, rfl⟩)
      have disR : Pairwise fun i j => Disjoint (RR i) (RR j) := by
        intro i j hin
        refine disjoint_image_of_injective Subtype.val_injective ?_
        exact Set.disjoint_left.2 fun x hx hy => Finset.disjoint_left.1 (hResDis hin) hx hy
      have avoidM (i : Fin 2) (v : B.Vertex) : Disjoint (RR i) (M.bag v) := by
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨x, hx, rfl⟩ ⟨z, _, hzx⟩
        have hzx' : x.val = z.val.val := hzx
        have hz : z.val = x := Subtype.val_injective hzx'.symm
        exact z.2 (hz.symm ▸ (hRes i).2 hx)
      have contactRes (i : Fin 3) (j : Fin 2) : ∃ y ∈ RR j, G.Adj (root i) y := by
        obtain ⟨x, hx, h⟩ := (mem_mixedSupports.1 (hRes j).1).2.2.2 _ (hroot i)
        exact ⟨x.val, ⟨x, hx, rfl⟩, h⟩
      refine facial_cover_of_reserved_mixed_triple fmw P.drawing B.threeConnected B.internallyConnected
        hfree M tar hAnchor root RR connected disR (fun i j h => hrootOutside i (inside j h)) avoidM
        (by
          rintro i v ⟨z, _, hz⟩
          have hEq : root i = z.val.val := hz
          exact hrootOutside i (hEq.symm ▸ z.val.2)) contactRes (candidate L) 60 ?_ ?_ ?_ ?_
      · intro J hJ
        exact ⟨(mem_mixedSupports.1 hJ).1, (mem_mixedSupports.1 hJ).2.1⟩
      · intro J hJ v hv
        have hh := (mem_mixedSupports.1 hJ).2.2.1 v hv
        exact (degEq hh.1).le.trans hh.2
      · intro J hJ _ v hv w evw
        exact hreg v ((mem_mixedSupports.1 hJ).2.2.1 v hv).1 w evw
      · intro J hJ i
        exact (mem_mixedSupports.1 hJ).2.2.2 _ (hroot i)
    · exact ⟨∅, by simp, by simp, fun S hS => (hs ⟨S, hS⟩).elim⟩
  obtain ⟨faces, hf, hfCard, hfCover⟩ := union_facial_covers_for_triples P.drawing triples candidate 60 localCover
  have cover (S : Finset B.Vertex) (hcS : (B.graph.induce (S : Set B.Vertex)).Connected)
      (hsS : S.card ≤ 2) (hgood : ∀ v ∈ S, v ∉ E ∧ degree F (a v) ≤ 60)
      (hl : 3 ≤ (⋃ v ∈ S, labs v).ncard) : ∃ f ∈ faces, ∃ v ∈ S, P.drawing.pt v ∈ frontier f := by
    obtain ⟨L', hsub, hcard⟩ := Set.exists_subset_card_eq hl
    let L := (Set.toFinite L').toFinset
    have hL : L ∈ triples := by
      refine Finset.mem_powersetCard.2 ⟨?_, ?_⟩
      · intro x hx
        have hx' := hsub ((Set.toFinite L').mem_toFinset.1 hx)
        obtain ⟨v, _, he⟩ := mem_iUnion₂.1 hx'
        exact he.1
      · rw [← ncard_eq_toFinset_card _ (Set.toFinite L')]
        exact hcard
    refine hfCover L hL S (mem_mixedSupports.2 ⟨hcS, hsS, hgood, ?_⟩)
    intro x hx
    obtain ⟨v, hv, he⟩ := mem_iUnion₂.1 (hsub ((Set.toFinite L').mem_toFinset.1 hx))
    exact ⟨v, hv, he.2⟩
  refine ⟨R, L, B, P, E, faces, hR, hbig, ?_, hf, ?_, open_embedding_off_contracted_bag_edges P, ?_, ?_, ?_⟩
  · change E.card ≤ 4 * e + 60 * T.card + 4 * 61 * q
    omega
  · simpa [triples, Finset.card_powersetCard] using hfCard
  · intro v hv
    exact ⟨extNbr hv, (good₀ hv).2.2.2.2,
      retained_anchor_off_contracted_bag_edges B _ v (good₀ hv).1,
      P.points v (B.anchor v) (B.anchored v),
      fun w e => incident_line_of_retained_vertex B P v w (good₀ hv).1 e,
      fun u w evu euw evw => triangle_facial_of_no_degree_three_neighbour P.drawing
        B.threeConnected B.internallyConnected evu euw evw (hreg v hv)⟩
  · intro v hv hd hl
    change degree F (a v) ≤ 60 at hd
    change 3 ≤ (labs v).ncard at hl
    have conn : (B.graph.induce (({v} : Finset B.Vertex) : Set B.Vertex)).Connected := by
      rw [connected_iff]
      have ht : (({v} : Finset B.Vertex) : Set B.Vertex) = {v} := Finset.coe_singleton v
      rw [ht]
      exact ⟨Preconnected.of_subsingleton, ⟨⟨v, rfl⟩⟩⟩
    obtain ⟨f, hf, w, hw, hpt⟩ := cover {v} conn (by simp)
      (by simpa using And.intro hv hd) (by simpa using hl)
    exact ⟨f, hf, (Finset.mem_singleton.1 hw) ▸ hpt⟩
  · intro v hv w hw evw hdv hdw hl
    change degree F (a v) ≤ 60 at hdv
    change degree F (a w) ≤ 60 at hdw
    change 3 ≤ (labs v ∪ labs w).ncard at hl
    have conn : (B.graph.induce (({v, w} : Finset B.Vertex) : Set B.Vertex)).Connected := by
      rw [connected_iff]
      refine ⟨?_, ⟨⟨v, by simp⟩⟩⟩
      intro x y
      rcases Finset.mem_insert.1 x.2 with hx | hx <;> rcases Finset.mem_insert.1 y.2 with hy | hy
      · have he : x = y := Subtype.ext (hx.trans hy.symm)
        subst y
        exact Reachable.rfl
      · have hh := Finset.mem_singleton.1 hy
        have exy : (B.graph.induce (({v, w} : Finset B.Vertex) : Set B.Vertex)).Adj x y :=
          show B.graph.Adj x.val y.val from hx.symm ▸ hh.symm ▸ evw
        exact exy.reachable
      · have hh := Finset.mem_singleton.1 hx
        have exy : (B.graph.induce (({v, w} : Finset B.Vertex) : Set B.Vertex)).Adj x y :=
          show B.graph.Adj x.val y.val from hh.symm ▸ hy.symm ▸ evw.symm
        exact exy.reachable
      · have he : x = y := Subtype.ext ((Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm)
        subst y
        exact Reachable.rfl
    have cardPair : ({v, w} : Finset B.Vertex).card ≤ 2 := (Finset.card_insert_le v {w}).trans (by simp)
    obtain ⟨f, hf, x, hx, hpt⟩ := cover {v, w} conn cardPair
      (by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | h
        · exact ⟨hv, hdv⟩
        · obtain rfl := Finset.mem_singleton.1 h
          exact ⟨hw, hdw⟩)
      (by simpa [Finset.mem_insert] using hl)
    rcases Finset.mem_insert.1 hx with rfl | h
    · exact ⟨f, hf, Or.inl hpt⟩
    · obtain rfl := Finset.mem_singleton.1 h
      exact ⟨f, hf, Or.inr hpt⟩

end Paper2.HighTangle
