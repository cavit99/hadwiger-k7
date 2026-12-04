module

public import Paper2.ExtLinkages.ExcursionBlocking
public import Paper2.Basic
import Paper2.ExtLinkages.ExcursionReturns
import Paper2.ExtLinkages.ScreenWidth
import Paper2.ExtLinkages.SubdivisionMinor
import GraphMinor.GM03.Section4a
import GraphMinor.GM01.SubdivisionConnected
import GraphMinor.GM09.Section10c
import GraphMinor.GM09.Section9
import GraphMinor.GM09.Section11b

/-! The screen bound for clean returns of a linkage in a nested society.
This is the path-only case of the excursion bound in KNTW (10.2). -/

@[expose] public section

namespace Paper2.ExtLinkages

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

/-- A nonempty family of returns has one whose pocket is minimal under
inclusion. There are only finitely many underlying annular paths, and
the drawing of each path determines its pocket. -/
theorem exists_minimal_inner_return {V E : Type} {N : Neighborhood V E}
    {D : Presentation N} (hclean : IsCleanPresentation D) (valid : InnerReturn D → Prop)
    (hex : ∃ P, valid P) :
    ∃ P, valid P ∧ ∀ Q, valid Q → Q.pocket ⊆ P.pocket → P.pocket ⊆ Q.pocket := by
  let pockets (R : Graph V E) : Set (Set EuclideanPlane) :=
    {L | ∃ P : InnerReturn D, P.graph = R ∧ P.pocket = L}
  have unique (R : Graph V E) : (pockets R).Subsingleton := by
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
    have hd : graphDrawingSubgraphU D.Γ P.graph = graphDrawingSubgraphU D.Γ Q.graph :=
      congrArg (graphDrawingSubgraphU D.Γ) (hP.trans hQ.symm)
    exact subset_antisymm
      (Q.ear.subset_of_open_subset P.ear (sdiff_subset.trans (hd ▸ Q.ear.c_subset_L)))
      (P.ear.subset_of_open_subset Q.ear (sdiff_subset.trans (hd.symm ▸ P.ear.c_subset_L)))
  have hfinite : (InnerReturn.pocket '' {P : InnerReturn D | valid P}).Finite := by
    refine (hclean.finite_subgraphs.biUnion fun R _ => (unique R).finite).subset ?_
    rintro _ ⟨P, _, rfl⟩
    exact mem_iUnion₂.mpr ⟨P.graph, P.path.le, ⟨P, rfl, rfl⟩⟩
  exact hfinite.exists_minimalFor' InnerReturn.pocket _ hex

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

private theorem connected_ring {V E : Type} {G C : Graph V E} (h : IsGraphCircuit G C) :
    GraphConnected C := by
  obtain ⟨_, u, W, _, _, hV, hE⟩ := h
  have heq : walkSubgraph W = C :=
    (Compatible.of_le_le (walkSubgraph_le W) le_rfl).ext
      ((vertexSet_walkSubgraph W).trans hV.symm) ((edgeSet_walkSubgraph W).trans hE.symm)
  exact heq ▸ GM03.graphConnected_walkSubgraph W

/-- In bounded treewidth a family of returns cannot continue nesting
inside each other's pockets through too many rings. The extension
hypothesis can be supplied by an edge-minimal linkage or forest. -/
theorem bounded_width_returns_of_nested_extensions {V : Type} [Finite V] {G : SimpleGraph V}
    {N : Neighborhood V (Sym2 V)} (hNG : N.G ≤ Graph.ofSimpleGraph G)
    {D : Presentation N} (hclean : IsCleanPresentation D)
    {s w : ℕ} {C : Fin s → Graph V (Sym2 V)} (hC : N.IsNest D C)
    (K : Fin s → Set EuclideanPlane) (hK : ∀ j, IsClosedDisc (K j))
    (hbd : ∀ j, discBd (K j) = graphDrawingSubgraphU D.Γ (C j))
    (hinner : ∀ j, D.Δ₀ ⊆ interior (K j))
    (hnest : ∀ j k : Fin s, j < k → K j ⊆ interior (K k))
    (hwidth : GM10.treeWidthPlusOne (asHypergraph G) ≤ w)
    (admissible : InnerReturn D → Prop)
    (hstep : ∀ (P : InnerReturn D), admissible P → ∀ (j : Fin s) {v : V},
      v ∈ V(P.graph) → vertexPt D.Γ v ∉ K j →
      ∃ Q : InnerReturn D, admissible Q ∧ (V(Q.graph) ∩ V(C j)).Nonempty ∧
        Q.pocket ⊆ P.pocket ∧ Q.pocket \ D.Δ₀ ⊆ interior P.pocket) :
    ∀ P : InnerReturn D, admissible P → ∀ j : Fin s, 2 * w ≤ j.val →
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
  have chains (n : ℕ) : ∀ (T : R), admissible T → ∀ (k : Fin s), w + n ≤ k.val →
      (V(T.graph) ∩ V(C k)).Nonempty →
      ∃ M : Fin (n + 1) → R, (∀ t, (M t).pocket ⊆ T.pocket) ∧
        Pairwise (fun t u => Disjoint
          (V((M t).graph) \ {(M t).a, (M t).b}) (V((M u).graph) \ {(M u).a, (M u).b})) ∧
        ∀ t (l : Fin (w + 1)), ∃ (hl : l.val < s),
          ((V((M t).graph) \ {(M t).a, (M t).b}) ∩ V(C ⟨l.val, hl⟩)).Nonempty := by
    induction n with
    | zero =>
      intro T hAdm k hk hmeet
      obtain ⟨v, hvT, hvk⟩ := hmeet
      refine ⟨fun _ => T, fun _ => Subset.rfl, ?_, ?_⟩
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
      obtain ⟨M, hML, hdis, hM⟩ := ih U hU l (show w + n ≤ k.val - 1 by omega) hmeetQ
      have hfirst : ∀ u, Disjoint (V(T.graph) \ {T.a, T.b})
          (V((M u).graph) \ {(M u).a, (M u).b}) := by
        intro u
        refine disjoint_left.mpr fun z hzT hzM => ?_
        have hout := pocket_open (M u) hzM
        have hi := hLi ⟨hML u hout.1, hout.2⟩
        rw [interior_eq_discInt_plane T.ear.disc] at hi
        exact hi.2 (T.ear.bdL ▸ Or.inr (vertexPt_mem_subgraphU D.Γ hzT.1 T.path.le))
      refine ⟨Fin.cases T M, ?_, ?_, ?_⟩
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
  obtain ⟨M, _, hMd, hMeet⟩ := chains w P hp j (by omega) ⟨q, hqP, hqC⟩
  have hwS : w < s := by have := j.isLt; omega
  let k (l : Fin (w + 1)) : Fin s := ⟨l.val, l.isLt.trans_le hwS⟩
  let R₁ (l : Fin (w + 1)) := V(C (k l))
  let R₂ (t : Fin (w + 1)) := V((M t).graph) \ {(M t).a, (M t).b}
  have hk : Function.Injective k := fun _ _ h =>
    Fin.ext (congrArg (fun z : Fin s => z.val) h)
  have hR₁ (l) : (G.induce (R₁ l)).Connected :=
    connected_induced_of_graphConnected ((hC.1 (k l)).1.trans hNG) (connected_ring (hC.1 (k l)))
  have hR₂ (t) : (G.induce (R₂ t)).Connected := by
    obtain ⟨_, h⟩ := hMeet t 0
    obtain ⟨A, hA, hc, heq⟩ := connected_return_interior (M t).path (M t).ne
      (h.mono inter_subset_left)
    change (G.induce (V((M t).graph) \ {(M t).a, (M t).b})).Connected
    rw [← heq]
    exact connected_induced_of_graphConnected (hA.trans ((M t).path.le.trans hNG)) hc
  have hh := min_le_treewidth_plus_one_of_crossing_families G R₁ R₂ hR₁ hR₂
    (fun _ _ h => hC.2.1 (hk.ne h)) hMd (by
      intro l t
      obtain ⟨_, z, hz₁, hz₂⟩ := hMeet t l
      exact ⟨z, hz₂, hz₁⟩)
  rw [min_self] at hh
  exact (Nat.not_succ_le_self w) (hh.trans hwidth)

/-- A bounded-treewidth host has a minimum linkage whose clean returns
meet none of the rings of index at least twice the width bound.
Rings here are numbered from zero, starting at the inner boundary. -/
theorem bounded_width_clean_returns {V : Type} [Finite V] {G : SimpleGraph V}
    {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    (hSG : S.G ≤ Graph.ofSimpleGraph G) (hcomp : S.IsComposition S₀ N)
    {D : Presentation N} (hclean : IsCleanPresentation D)
    {s r w : ℕ} {C : Fin s → Graph V (Sym2 V)} (hC : N.IsNest D C)
    (K : Fin s → Set EuclideanPlane) (hK : ∀ j, IsClosedDisc (K j))
    (hbd : ∀ j, discBd (K j) = graphDrawingSubgraphU D.Γ (C j))
    (hinner : ∀ j, D.Δ₀ ⊆ interior (K j)) (houter : ∀ j, Disjoint V(C j) N.Ω.bar)
    (hnest : ∀ j k : Fin s, j < k → K j ⊆ interior (K k))
    (hwidth : GM10.treeWidthPlusOne (asHypergraph G) ≤ w)
    (a b : Fin r → V) (ha : ∀ i, a i ∈ N.Ω.bar) (hb : ∀ i, b i ∈ N.Ω.bar)
    (hex : ∃ F : Fin r → Graph V (Sym2 V),
      (∀ i, IsGraphPathWithEnds S.G (F i) (a i) (b i) ∧ V(F i) ∩ N.Ω.bar = {a i, b i}) ∧
      Pairwise (fun i j => Disjoint V(F i) V(F j))) :
    ∃ F : Fin r → Graph V (Sym2 V),
      (∀ i, IsGraphPathWithEnds S.G (F i) (a i) (b i) ∧ V(F i) ∩ N.Ω.bar = {a i, b i}) ∧
      Pairwise (fun i j => Disjoint V(F i) V(F j)) ∧
      ∀ (P : LinkageReturn D F) (j : Fin s), 2 * w ≤ j.val → Disjoint V(P.graph) V(C j) := by
  classical
  obtain ⟨F, hF, hd, hstep⟩ := exists_linkage_with_nested_returns hcomp hclean hC a b ha hb hex
  refine ⟨F, hF, hd, ?_⟩
  let admissible (T : InnerReturn D) : Prop := ∃ i, T.graph ≤ F i
  have hs : ∀ (P : InnerReturn D), admissible P → ∀ (j : Fin s) {v : V},
      v ∈ V(P.graph) → vertexPt D.Γ v ∉ K j →
      ∃ Q : InnerReturn D, admissible Q ∧ (V(Q.graph) ∩ V(C j)).Nonempty ∧
        Q.pocket ⊆ P.pocket ∧ Q.pocket \ D.Δ₀ ⊆ interior P.pocket := by
    rintro P ⟨i, hi⟩ j v hv hvo
    obtain ⟨l, _, Q, x, y, hQF, hmeetQ, hQ, hxy, hx, hy, hQd, L, A, B, hear, hLT, hLi⟩ :=
      hstep i j P.path hi hv hvo (hK j) (hbd j) (hinner j) (houter j) P.pocket_inside P.ear
    exact ⟨⟨Q, x, y, hQ, hxy, hx, hy, hQd, L, A, B, hear, hLT.trans P.pocket_inside⟩,
      ⟨l, hQF⟩, hmeetQ, hLT, hLi⟩
  intro P j hj
  exact bounded_width_returns_of_nested_extensions (hcomp.1.1.2.1.trans hSG) hclean hC
    K hK hbd hinner hnest hwidth admissible hs P.toInnerReturn ⟨P.index, P.sub⟩ j hj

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

end Paper2.ExtLinkages
