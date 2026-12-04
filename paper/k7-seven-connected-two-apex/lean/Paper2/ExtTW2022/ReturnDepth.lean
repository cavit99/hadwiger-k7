module

public import Paper2.ExtTW2022.ReturnPockets
public import Paper2.ExtTW2022.GraphLinkageWidth
import Paper2.ExtTW2022.ReturnGeometry
import Paper2.ExtTW2022.NestedReturnBound
import GraphMinor.GM03.Section4a
import GraphMinor.GM01.SubdivisionConnected
import GraphMinor.GM01.SimplificationConnected
import GraphMinor.GM09.Section10c
import GraphMinor.GM09.Section9
import GraphMinor.GM09.Section11b

/-! Bounds for clean returns in a nested society. The geometric induction
comes from `Paper2.ExtLinkages.ExcursionWidth` at revision `1c321dc`. -/

@[expose] public section

namespace Paper2.ExtTW2022

open Graph Set GraphMinor GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface
open Topology

/-- A path returning to the inner boundary, with its pocket in the outer disc. -/
structure InnerReturn {V E : Type} {N : Neighborhood V E} (D : Presentation N) where
  graph : Graph V E
  a : V
  b : V
  path : IsGraphPathWithEnds N.G graph a b
  ne : a ≠ b
  a_mem : a ∈ N.Ω₀.bar
  b_mem : b ∈ N.Ω₀.bar
  disjoint_inner : Disjoint (V(graph) \ {a, b}) N.Ω₀.bar
  pocket : Set EuclideanPlane
  nearArc : Set EuclideanPlane
  farArc : Set EuclideanPlane
  ear : EarData D.Δ₀ (graphDrawingSubgraphU D.Γ graph) pocket nearArc farArc
    (vertexPt D.Γ a) (vertexPt D.Γ b)
  pocket_inside : pocket ⊆ D.Δ

/-- A return lying on one path of a linkage. -/
structure LinkageReturn {V E : Type} {N : Neighborhood V E} (D : Presentation N)
    {r : ℕ} (F : Fin r → Graph V E) extends InnerReturn D where
  index : Fin r
  sub : graph ≤ F index

private theorem path_drop_first {V E : Type} {G P : Graph V E} {a b : V}
    (hP : IsGraphPathWithEnds G P a b) (hne : a ≠ b) :
    ∃ R ≤ P, ∃ u, IsGraphPathWithEnds G R u b ∧ V(R) = V(P) \ {a} := by
  obtain ⟨hPG, W, hW, hVP, _⟩ := hP
  cases W with
  | nil _ => exact (hne rfl).elim
  | @cons _ u _ e hlink rest =>
    have h : a ∉ rest.support ∧ rest.support.Nodup := List.nodup_cons.mp hW
    refine ⟨walkSubgraph rest, walkSubgraph_le rest, u,
      (isGraphPathWithEnds_walkSubgraph h.2).mono hPG, ?_⟩
    rw [vertexSet_walkSubgraph, hVP]
    ext v
    simp only [mem_ofPred_eq, GraphWalk.support_cons, List.mem_cons, mem_sdiff, mem_singleton_iff]
    exact ⟨fun hv => ⟨Or.inr hv, fun he => h.1 (he ▸ hv)⟩, fun hv => hv.1.resolve_left hv.2⟩

private theorem connected_return_interior {V E : Type} {G P : Graph V E} {a b : V}
    (hP : IsGraphPathWithEnds G P a b) (hne : a ≠ b)
    (hinner : (V(P) \ {a, b}).Nonempty) :
    ∃ R ≤ P, GraphConnected R ∧ V(R) = V(P) \ {a, b} := by
  obtain ⟨R, hRP, u, hR, hRv⟩ := path_drop_first hP hne
  have hne' : b ≠ u := by
    rintro rfl
    obtain ⟨x, hx, hn⟩ := hinner
    have hxR : x ∈ V(R) := hRv ▸ ⟨hx, fun h => hn (Or.inl h)⟩
    rw [hR.eq_of_same_ends.1, mem_singleton_iff] at hxR
    exact hn (Or.inr hxR)
  obtain ⟨T, hTR, _, hT, hTv⟩ := path_drop_first hR.symm hne'
  exact ⟨T, hTR.trans hRP, GM01.graphConnected_of_isGraphPath hT, by
    rw [hTv, hRv, Set.sdiff_sdiff, singleton_union]⟩

private theorem connected_induced_of_graphConnected {V E : Type} [Finite V] [Finite E]
    {G K : Graph V E} (hK : K ≤ G) (h : GraphConnected K) :
    ((finiteGraphHypergraph G).skeleton.induce V(K)).Connected := by
  let f : K.toSimpleGraph →g (finiteGraphHypergraph G).skeleton.induce V(K) := {
    toFun := id
    map_rel' := by
      intro x y hxy
      obtain ⟨hne, e, he⟩ := hxy
      have hm := hK.isLink_mono he
      exact ⟨Subtype.val_injective.ne hne, e, hm.inc_left, hm.inc_right⟩ }
  exact (GM01.toSimpleGraph_connected h).map f (fun x => ⟨x, rfl⟩)

/-- In bounded treewidth a family of returns cannot continue nesting
inside each other's pockets through too many rings. The extension
hypothesis can be supplied by an edge-minimal linkage or forest. The width
is measured in a graph containing the returns and a connected spanning
subgraph of each ring. -/
theorem bounded_width_returns_of_nested_extensions {V E : Type} [Finite V] [Finite E]
    {G : Graph V E} {N : Neighborhood V E}
    {D : Presentation N} (hclean : IsCleanPresentation D)
    {s w : ℕ} {C : Fin s → Graph V E} (hC : N.IsNest D C)
    (K : Fin s → Set EuclideanPlane) (hK : ∀ j, IsClosedDisc (K j))
    (hbd : ∀ j, discBd (K j) = graphDrawingSubgraphU D.Γ (C j))
    (hinner : ∀ j, D.Δ₀ ⊆ interior (K j))
    (hnest : ∀ j k : Fin s, j < k → K j ⊆ interior (K k))
    (hwidth : GM10.treeWidthPlusOne (finiteGraphHypergraph G) ≤ w)
    (admissible : InnerReturn D → Prop)
    (hReturn : ∀ P : InnerReturn D, admissible P → P.graph ≤ G)
    (hRings : ∀ j, ∃ B ≤ G, GraphConnected B ∧ V(B) = V(C j))
    (hstep : ∀ (P : InnerReturn D), admissible P → ∀ (j : Fin s) {v : V},
      v ∈ V(P.graph) → vertexPt D.Γ v ∉ K j →
      ∃ Q : InnerReturn D, admissible Q ∧ (V(Q.graph) ∩ V(C j)).Nonempty ∧
        Q.pocket ⊆ P.pocket ∧ Q.pocket \ D.Δ₀ ⊆ interior P.pocket) :
    ∀ P : InnerReturn D, admissible P → ∀ j : Fin s, 4 * w ≤ j.val →
      Disjoint V(P.graph) V(C j) := by
  classical
  intro P hp j hj
  by_contra hn
  obtain ⟨q, hqP, hqC⟩ := not_disjoint_iff_nonempty_inter.mp hn
  let R := InnerReturn D
  have onRing (k : Fin s) (v : V) (hv : v ∈ V(C k)) : vertexPt D.Γ v ∈ discBd (K k) :=
    hbd k ▸ vertexPt_mem_subgraphU D.Γ hv (hC.1 k).1
  have hCi (k : Fin s) : Disjoint V(C k) N.Ω₀.bar := by
    refine disjoint_left.mpr fun z hz hz₀ => ?_
    have hi := hinner k (Surface.discBd_subset _ (hclean.vertexPt_mem_discBd hz₀))
    rw [interior_eq_discInt_plane (hK k)] at hi
    exact hi.2 (onRing k z hz)
  have earlier {l k : Fin s} (h : l < k) {v : V} (hv : v ∈ V(C k)) :
      vertexPt D.Γ v ∉ K l := by
    intro hvK
    have hi := hnest l k h hvK
    rw [interior_eq_discInt_plane (hK k)] at hi
    exact hi.2 (onRing k v hv)
  have pocket_open (T : R) {v : V} (hv : v ∈ V(T.graph) \ {T.a, T.b}) :
      vertexPt D.Γ v ∈ T.pocket \ D.Δ₀ :=
    ⟨T.ear.c_subset_L (vertexPt_mem_subgraphU D.Γ hv.1 T.path.le),
      hclean.vertexPt_not_mem (T.path.le.vertexSet_mono hv.1)
        (disjoint_left.mp T.disjoint_inner hv)⟩
  have meet_before (T : R) {k l : Fin s} (hlk : l ≤ k) (v : V)
      (hvT : v ∈ V(T.graph)) (hvk : v ∈ V(C k)) :
      ((V(T.graph) \ {T.a, T.b}) ∩ V(C l)).Nonempty := by
    have hmeet : (V(T.graph) ∩ V(C l)).Nonempty := by
      by_cases e : l = k
      · subst l
        exact ⟨v, hvT, hvk⟩
      · have hav : graphDrawingVertexSet D.Γ T.a ⊆ K l := by
          rw [vertexSet_eq_vertexPt D.Γ (N.bar₀_subset T.a_mem), singleton_subset_iff]
          exact interior_subset (hinner l (Surface.discBd_subset _ (hclean.vertexPt_mem_discBd T.a_mem)))
        have hvout : ¬ graphDrawingVertexSet D.Γ v ⊆ K l := by
          rw [vertexSet_eq_vertexPt D.Γ (T.path.le.vertexSet_mono hvT), singleton_subset_iff]
          exact earlier (lt_of_le_of_ne hlk e) hvk
        obtain ⟨Q, hQT, _, hQ⟩ := T.path.exists_subpath T.path.left_mem hvT
        exact (contact_between_inside_and_outside D.Γ (hK l) (hC.1 l).1 (hbd l) hQ hav hvout).mono
          (inter_subset_inter_left _ hQT.vertexSet_mono)
    obtain ⟨z, hz, hzC⟩ := hmeet
    refine ⟨z, ⟨hz, ?_⟩, hzC⟩
    rintro (rfl | rfl)
    · exact disjoint_left.mp (hCi l) hzC T.a_mem
    · exact disjoint_left.mp (hCi l) hzC T.b_mem
  have chains (n : ℕ) : ∀ (T : R), admissible T → ∀ (k : Fin s), 2 * w + n ≤ k.val →
      (V(T.graph) ∩ V(C k)).Nonempty →
      ∃ M : Fin (n + 1) → R, (∀ t, admissible (M t)) ∧ (∀ t, (M t).pocket ⊆ T.pocket) ∧
        Pairwise (fun t u => Disjoint
          (V((M t).graph) \ {(M t).a, (M t).b}) (V((M u).graph) \ {(M u).a, (M u).b})) ∧
        ∀ t (l : Fin (2 * w + 1)), ∃ (hl : l.val < s),
          ((V((M t).graph) \ {(M t).a, (M t).b}) ∩ V(C ⟨l.val, hl⟩)).Nonempty := by
    induction n with
    | zero =>
      intro T hAdm k hk hmeet
      obtain ⟨v, hvT, hvk⟩ := hmeet
      refine ⟨fun _ => T, fun _ => hAdm, fun _ => Subset.rfl, ?_, ?_⟩
      · intro t u h
        exact (h (Fin.ext (by have := t.isLt; have := u.isLt; omega))).elim
      · intro _ l
        have hl : l.val < s := by have := l.isLt; have := k.isLt; omega
        exact ⟨hl, meet_before T (l := ⟨l.val, hl⟩) (show l.val ≤ k.val by
          have := l.isLt
          omega) v hvT hvk⟩
    | succ n ih =>
      intro T hAdm k hk hmeet
      obtain ⟨v, hvT, hvk⟩ := hmeet
      let l : Fin s := ⟨k.val - 1, by have := k.isLt; omega⟩
      have hl : l < k := show k.val - 1 < k.val by omega
      obtain ⟨U, hU, hmeetQ, hLT, hLi⟩ := hstep T hAdm l hvT (earlier hl hvk)
      obtain ⟨M, hMadm, hML, hdis, hM⟩ := ih U hU l (show 2 * w + n ≤ k.val - 1 by omega) hmeetQ
      have hfirst : ∀ u, Disjoint (V(T.graph) \ {T.a, T.b})
          (V((M u).graph) \ {(M u).a, (M u).b}) := by
        intro u
        refine disjoint_left.mpr fun z hzT hzM => ?_
        have hout := pocket_open (M u) hzM
        have hi := hLi ⟨hML u hout.1, hout.2⟩
        rw [interior_eq_discInt_plane T.ear.disc] at hi
        exact hi.2 (T.ear.bdL ▸ Or.inr (vertexPt_mem_subgraphU D.Γ hzT.1 T.path.le))
      refine ⟨Fin.cases T M, Fin.cases hAdm hMadm, ?_, ?_, ?_⟩
      · intro t
        refine Fin.cases Subset.rfl (fun t => (hML t).trans hLT) t
      · intro t u h
        refine Fin.cases ?_ (fun t => ?_) t u h
        · exact Fin.cases (fun h => (h rfl).elim) (fun u _ => hfirst u)
        · exact Fin.cases (fun _ => (hfirst t).symm) (fun u h => hdis (fun e => h (congrArg Fin.succ e)))
      · intro t
        refine Fin.cases ?_ hM t
        intro i
        have hi : i.val < s := by have := i.isLt; have := k.isLt; omega
        exact ⟨hi, meet_before T (l := ⟨i.val, hi⟩) (show i.val ≤ k.val by
          have := i.isLt
          omega) v hvT hvk⟩
  obtain ⟨M, hAdm, _, hMd, hMeet⟩ := chains (2 * w) P hp j (by omega) ⟨q, hqP, hqC⟩
  have hwS : 2 * w < s := by have := j.isLt; omega
  let k (l : Fin (2 * w + 1)) : Fin s := ⟨l.val, l.isLt.trans_le hwS⟩
  let R₁ (l : Fin (2 * w + 1)) := V(C (k l))
  let R₂ (t : Fin (2 * w + 1)) := V((M t).graph) \ {(M t).a, (M t).b}
  have hk : Function.Injective k := fun _ _ h =>
    Fin.ext (congrArg (fun j : Fin s => j.val) h)
  let H := finiteGraphHypergraph G
  choose B hBG hBConn hBV using fun l : Fin (2 * w + 1) => hRings (k l)
  have hR₁ (l) : (H.skeleton.induce (R₁ l)).Connected := by
    change (H.skeleton.induce V(C (k l))).Connected
    rw [← hBV l]
    exact connected_induced_of_graphConnected (hBG l) (hBConn l)
  have hR₂ (t) : (H.skeleton.induce (R₂ t)).Connected := by
    obtain ⟨_, h⟩ := hMeet t 0
    obtain ⟨A, hA, hc, heq⟩ := connected_return_interior (M t).path (M t).ne
      (h.mono inter_subset_left)
    change (H.skeleton.induce (V((M t).graph) \ {(M t).a, (M t).b})).Connected
    rw [← heq]
    exact connected_induced_of_graphConnected (hA.trans (hReturn (M t) (hAdm t))) hc
  have hIntersection (l t : Fin (2 * w + 1)) : (R₁ l ∩ R₂ t).Nonempty := by
    obtain ⟨_, z, hz₁, hz₂⟩ := hMeet t l
    exact ⟨z, hz₂, hz₁⟩
  have hConn (i : Fin (2 * w + 1)) : (H.skeleton.induce (R₁ i ∪ R₂ i)).Connected :=
    H.skeleton.induce_union_connected (hR₁ i).preconnected (hR₂ i).preconnected (hIntersection i i)
  have hSub (i : Fin (2 * w + 1)) : R₁ i ∪ R₂ i ⊆ H.vertexSet := by
    change V(C (k i)) ∪ R₂ i ⊆ V(G)
    rw [← hBV i]
    exact union_subset (hBG i).vertexSet_mono
      (sdiff_subset.trans (hReturn (M i) (hAdm i)).vertexSet_mono)
  have hh := twice_treeWidthPlusOne_ge_of_nested_returns H R₁ R₂
    hSub hConn (fun _ _ h => hC.2.1 (hk.ne h)) hMd
    (fun l t _ => hIntersection l t)
  change 2 * w + 1 ≤ 2 * GM10.treeWidthPlusOne (finiteGraphHypergraph G) at hh
  omega

/-- The middle part of a linkage path between its first and last inner
contacts avoids the rings excluded by the clean-return bound. This lets
the middle part remain fixed while GM09 combs the radial legs. -/
theorem middle_path_avoids_retained_ring {V E : Type} {S S₀ : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition S₀ N) {D : Presentation N}
    (hclean : IsCleanPresentation D)
    {r : ℕ} {F : Fin r → Graph V E} {i : Fin r} {M K : Graph V E} (hK : K ≤ N.G)
    (hKi : Disjoint V(K) N.Ω₀.bar)
    (hNo : ∀ T : LinkageReturn D F, Disjoint V(T.graph) V(K))
    {a b : V} (hM : IsGraphPathWithEnds S.G M a b) (hMF : M ≤ F i)
    (ha : a ∈ N.Ω₀.bar) (hb : b ∈ N.Ω₀.bar) :
    Disjoint V(M) V(K) := by
  classical
  have hSep := hcomp.1.1
  have hV₀ : N.Ω₀.bar = V(S₀.G) ∩ V(N.G) := hcomp.2.2.1 ▸ hcomp.2.2.2
  refine disjoint_left.mpr fun q hqM hqK => ?_
  have hqN := hK.vertexSet_mono hqK
  have hq₀ : q ∉ N.Ω₀.bar := disjoint_left.mp hKi hqK
  have hqCore : q ∉ V(S₀.G) := fun h => hq₀ (hV₀.symm ▸ ⟨h, hqN⟩)
  have firstInner {T : Graph V E} {t : V} (hT : IsGraphPathWithEnds S.G T q t)
      (ht : t ∈ N.Ω₀.bar) :
      ∃ U ≤ T, ∃ x ∈ N.Ω₀.bar, IsGraphPathWithEnds N.G U q x ∧
        Disjoint (V(U) \ {x}) N.Ω₀.bar := by
    obtain ⟨x, hx, U, _, hUT, _, hU, _, _, _, _, hd⟩ :=
      hT.exists_first_split_at_mem ⟨t, hT.right_mem, ht⟩
    have hU' := hU.mono hT.le
    have hsepU : Disjoint (V(U) \ {q, x}) (V(S₀.G) ∩ V(N.G)) := by
      rw [← hV₀]
      exact hd.mono_left (sdiff_subset_sdiff_right (singleton_subset_iff.mpr
        (mem_insert_of_mem _ (mem_singleton _))))
    have hUN := (le_or_le_of_isGraphPathWithEnds hSep hU' hsepU).resolve_left
      (fun h => hqCore (h.vertexSet_mono hU.left_mem))
    exact ⟨U, hUT, x, hx.2, hU'.of_le hUN, hd⟩
  obtain ⟨A, B, hAM, hBM, hA, hB, _, hAB, _⟩ := hM.exists_split_at hqM
  obtain ⟨U, hUA, x, hx, hU, hUd⟩ := firstInner (hA.symm.mono hM.le) ha
  obtain ⟨W, hWB, y, hy, hW, hWd⟩ := firstInner (hB.mono hM.le) hb
  have hUW : V(U) ∩ V(W) = {q} := subset_antisymm
    ((inter_subset_inter hUA.vertexSet_mono hWB.vertexSet_mono).trans hAB.subset)
    (singleton_subset_iff.mpr ⟨hU.left_mem, hW.left_mem⟩)
  have hxy : x ≠ y := by
    rintro rfl
    have hv : x ∈ V(U) ∩ V(W) := ⟨hU.right_mem, hW.right_mem⟩
    rw [hUW, mem_singleton_iff] at hv
    exact hq₀ (hv ▸ hx)
  let Q := subgraphUnion N.G U W
  have hQ : IsGraphPathWithEnds N.G Q x y := hU.symm.subgraphUnion hW hUW
  have hQM : Q ≤ M := by
    apply (Compatible.of_le_le (hQ.le.trans hSep.2.1) hM.le).le_iff.mpr
    change V(subgraphUnion N.G U W) ⊆ V(M) ∧ E(subgraphUnion N.G U W) ⊆ E(M)
    rw [vertexSet_subgraphUnion, edgeSet_subgraphUnion hU.le hW.le]
    exact ⟨union_subset (hUA.trans hAM).vertexSet_mono (hWB.trans hBM).vertexSet_mono,
      union_subset (hUA.trans hAM).edgeSet_mono (hWB.trans hBM).edgeSet_mono⟩
  have hQd : Disjoint (V(Q) \ {x, y}) N.Ω₀.bar := by
    rw [disjoint_left]
    rintro z ⟨hz, hn⟩ hz₀
    change z ∈ V(subgraphUnion N.G U W) at hz
    rw [vertexSet_subgraphUnion] at hz
    rcases hz with hz | hz
    · exact disjoint_left.mp hUd ⟨hz, fun h => hn (Or.inl h)⟩ hz₀
    · exact disjoint_left.mp hWd ⟨hz, fun h => hn (Or.inr h)⟩ hz₀
  obtain ⟨L, C, B, hear⟩ := exists_ear_of_return hclean hQ hxy hx hy hQd
  have hline := (graphDrawingSubgraphU_subset_U D.Γ Q).trans (D.U_subset.trans sdiff_subset)
  have hbd : discBd L ⊆ D.Δ := by
    rw [hear.bdL]
    exact union_subset (fun z hz => D.Δ₀_subset_Δ (Surface.discBd_subset _ (hear.A_subset hz))) hline
  have hLD : L ⊆ D.Δ := subset_of_discBd_subset D.isClosedDisc_Δ hear.disc hbd
  let T : LinkageReturn D F := ⟨⟨Q, x, y, hQ, hxy, hx, hy, hQd, L, C, B, hear, hLD⟩,
    i, hQM.trans hMF⟩
  exact disjoint_left.mp (hNo T) ((le_subgraphUnion_left hU.le hW.le).vertexSet_mono hU.left_mem) hqK

end Paper2.ExtTW2022
