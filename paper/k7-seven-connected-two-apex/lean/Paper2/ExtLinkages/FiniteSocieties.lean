module

public import Paper2.ExtLinkages.LargeSocietyMinors
import Paper2.ExtLinkages.TurtleSplit
public import Paper2.ExtLinkages.SeparatedDoublecross
import GraphMinor.Compute.Algorithm99TransportRural
import GraphMinor.GM09.Section11b
import GraphMinor.GM09.Basic
import Paper2.HandoffLifting
import Paper2.Elementary

/-! Restrict the ambient vertex type of a society to its finite graph
support, keeping the edge names, presentation and cyclic orders. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor GraphMinor.GM09 GraphMinor.Surface GraphMinor.Transport

private abbrev vertexIn {V : Type} (A : Set V) : A ↪ V := ⟨Subtype.val, Subtype.val_injective⟩

private abbrev supportedGraph {V E : Type} (A : Set V) (G : Graph V E) : Graph A E :=
  comapGraph (vertexIn A) (Function.Embedding.refl E) G

private theorem relabel_supportedGraph {V E : Type} {A : Set V} {G : Graph V E}
    (hG : V(G) ⊆ A) :
    relabelGraph (vertexIn A) (Function.Embedding.refl E) (supportedGraph A G) = G := by
  apply Graph.ext
  · ext v
    exact ⟨fun ⟨x, hx, he⟩ => he ▸ hx, fun hv => ⟨⟨v, hG hv⟩, hv, rfl⟩⟩
  · intro e x y
    rw [relabelGraph_isLink]
    constructor
    · rintro ⟨e', x', y', h, rfl, rfl, rfl⟩
      exact h
    · intro h
      exact ⟨e, ⟨x, hG h.left_mem⟩, ⟨y, hG h.right_mem⟩, h, rfl, rfl, rfl⟩

private theorem supportedGraph_edges {V E : Type} {A : Set V} {G : Graph V E} (hG : V(G) ⊆ A) :
    E(supportedGraph A G) = E(G) := by
  have h := congrArg Graph.edgeSet (relabel_supportedGraph hG)
  rw [edgeSet_relabelGraph, show (Function.Embedding.refl E : E → E) = id from rfl, image_id] at h
  exact h

private theorem supportedGraph_mono {V E : Type} {A : Set V} {G H : Graph V E} (h : G ≤ H) :
    supportedGraph A G ≤ supportedGraph A H :=
  ⟨preimage_mono h.vertexSet_mono, fun _ _ _ he => h.isLink_mono he⟩

private noncomputable def supportedOrder {V : Type} {A : Set V} (Ω : CyclicPerm V)
    (hΩ : Ω.bar ⊆ A) : CyclicPerm A := by
  classical
  let f (x : A) : A := if h : x.val ∈ Ω.bar then ⟨Ω x.val, hΩ (Ω.bijOn.mapsTo h)⟩ else x
  have hf (x : A) (hx : x.val ∈ Ω.bar) : (f x).val = Ω x.val := by
    simp only [f, hx, ↓reduceDIte]
  have hmem (x : A) (hx : x.val ∈ Ω.bar) : (f x).val ∈ Ω.bar := hf x hx ▸ Ω.bijOn.mapsTo hx
  refine ⟨Subtype.val ⁻¹' Ω.bar, f, Ω.finite_bar.preimage Subtype.val_injective.injOn, ?_, ?_⟩
  · refine ⟨fun x hx => hmem x hx, ?_, ?_⟩
    · intro x hx y hy hxy
      exact Subtype.ext (Ω.bijOn.injOn hx hy ((hf x hx).symm.trans ((congrArg Subtype.val hxy).trans (hf y hy))))
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := Ω.bijOn.surjOn hy
      exact ⟨⟨x, hΩ hx⟩, hx, Subtype.ext ((hf ⟨x, hΩ hx⟩ hx).trans hxy)⟩
  · intro x hx y hy
    obtain ⟨n, hn⟩ := Ω.single_orbit x.val hx y.val hy
    refine ⟨n, Subtype.ext (?_ : ((f^[n]) x).val = y.val)⟩
    have hit (k : ℕ) : ((f^[k]) x).val = (Ω.toFun^[k]) x.val := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf _ (ih.symm ▸ Ω.bijOn.mapsTo.iterate k hx), ih]
    exact (hit n).trans hn

private theorem supportedOrder_congr {V : Type} {A : Set V} {Ω Ψ : CyclicPerm V}
    {hΩ : Ω.bar ⊆ A} {hΨ : Ψ.bar ⊆ A} (h : Ω = Ψ) :
    supportedOrder Ω hΩ = supportedOrder Ψ hΨ := by
  subst Ψ
  rfl

private theorem supportedOrder_iterate {V : Type} {A : Set V} {Ω : CyclicPerm V}
    (hΩ : Ω.bar ⊆ A) {x : A} (hx : x.val ∈ Ω.bar) (n : ℕ) :
    (((supportedOrder Ω hΩ).toFun^[n]) x).val = (Ω.toFun^[n]) x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h : ((Ω.toFun^[n]) x.val) ∈ Ω.bar := Ω.bijOn.mapsTo.iterate n hx
    suffices step : ∀ (z : A), z.val ∈ Ω.bar → ((supportedOrder Ω hΩ).toFun z).val = Ω z.val by
      rw [step _ (ih.symm ▸ h), ih]
    intro z hz
    dsimp only [supportedOrder]
    rw [dite_eq_left hz]

private theorem supportedOrder_clockwise {V : Type} {A : Set V} {Ω : CyclicPerm V}
    (hΩ : Ω.bar ⊆ A) (L : List A) :
    (supportedOrder Ω hΩ).IsClockwiseSeq L ↔ Ω.IsClockwiseSeq (L.map Subtype.val) := by
  have hbar : (∀ v ∈ L, v.val ∈ Ω.bar) ↔ ∀ v ∈ L.map Subtype.val, v ∈ Ω.bar := by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  unfold CyclicPerm.IsClockwiseSeq
  rw [List.nodup_map_iff Subtype.val_injective]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨hm, hf⟩
    refine ⟨hbar.mp hm, fun i hi => ?_⟩
    have hi' : i < L.length := by simpa only [List.length_map] using hi
    obtain ⟨n, hn, hxy, hy, hmin⟩ := hf i hi'
    have hx := hm L[i] (List.getElem_mem hi')
    simp only [List.length_map, List.getElem_map]
    refine ⟨n, hn, (supportedOrder_iterate hΩ hx n).symm.trans (congrArg Subtype.val hxy),
      List.mem_map.mpr ⟨_, hy, rfl⟩, ?_⟩
    intro j hj hjn h
    obtain ⟨v, hv, he⟩ := List.mem_map.mp h
    exact hmin j hj hjn ((Subtype.ext (he.trans (supportedOrder_iterate hΩ hx j).symm)) ▸ hv)
  · rintro ⟨hm, hf⟩
    have hm' := hbar.mpr hm
    refine ⟨hm', fun i hi => ?_⟩
    have hi' : i < (L.map Subtype.val).length := by simpa only [List.length_map] using hi
    have hit := hf i hi'
    simp only [List.length_map, List.getElem_map] at hit
    obtain ⟨n, hn, hxy, hy, hmin⟩ := hit
    have hx := hm' L[i] (List.getElem_mem hi)
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hy
    refine ⟨n, hn, Subtype.ext ((supportedOrder_iterate hΩ hx n).trans hxy),
      (Subtype.ext he) ▸ hy, ?_⟩
    intro j hj hjn h
    exact hmin j hj hjn (List.mem_map.mpr ⟨_, h, supportedOrder_iterate hΩ hx j⟩)

private noncomputable def supportedSociety {V E : Type} {A : Set V} (S : Society V E)
    (h : V(S.G) ⊆ A) : Society A E :=
  ⟨supportedGraph A S.G, supportedOrder S.Ω (S.bar_subset.trans h),
    S.finite_V.preimage Subtype.val_injective.injOn, (supportedGraph_edges h).symm ▸ S.finite_E,
    fun _ hv => S.bar_subset hv⟩

private noncomputable def supportedNeighborhood {V E : Type} {A : Set V} (N : Neighborhood V E)
    (h : V(N.G) ⊆ A) : Neighborhood A E :=
  ⟨supportedGraph A N.G, supportedOrder N.Ω (N.bar_subset.trans h),
    supportedOrder N.Ω₀ (N.bar₀_subset.trans h), N.finite_V.preimage Subtype.val_injective.injOn,
    (supportedGraph_edges h).symm ▸ N.finite_E, fun _ hv => N.bar_subset hv, fun _ hv => N.bar₀_subset hv⟩

private noncomputable def supportedDrawing {V E : Type} {A : Set V} {G : Graph V E}
    (Γ : GraphDrawing G EuclideanPlane) (h : V(G) ⊆ A) : GraphDrawing (supportedGraph A G) EuclideanPlane where
  drawing := Γ.drawing
  iso := {
    vertexEquiv := ({
      toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, h x.property⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } : V(supportedGraph A G) ≃ V(G)).trans Γ.iso.vertexEquiv
    edgeEquiv := (equivOfEq (supportedGraph_edges h)).trans Γ.iso.edgeEquiv
    isLink_iff := by
      intro e x y
      exact Γ.iso.isLink_iff ⟨e.val, supportedGraph_edges h ▸ e.property⟩
        ⟨x.val.val, x.property⟩ ⟨y.val.val, y.property⟩ }

private theorem supportedDrawing_vertex {V E : Type} {A : Set V} {G : Graph V E}
    (Γ : GraphDrawing G EuclideanPlane) (h : V(G) ⊆ A) (v : A) :
    graphDrawingVertexSet (supportedDrawing Γ h) v = graphDrawingVertexSet Γ v.val := rfl

private theorem supportedDrawing_subgraph {V E : Type} {A : Set V} {G H : Graph V E}
    (Γ : GraphDrawing G EuclideanPlane) (hG : V(G) ⊆ A) (hH : H ≤ G) :
    graphDrawingSubgraphU (supportedDrawing Γ hG) (supportedGraph A H) =
      graphDrawingSubgraphU Γ H := by
  have hV : V(H) ⊆ A := hH.vertexSet_mono.trans hG
  have he (e : E) : graphDrawingEdgeSet (supportedDrawing Γ hG) e = graphDrawingEdgeSet Γ e := by
    by_cases hm : e ∈ E(G)
    · rw [graphDrawingEdgeSet_eq _ ((supportedGraph_edges hG).symm ▸ hm), graphDrawingEdgeSet_eq _ hm]
      rfl
    · simp only [graphDrawingEdgeSet, supportedGraph_edges hG, hm, iUnion_false]
  unfold graphDrawingSubgraphU
  rw [supportedGraph_edges hV]
  simp only [supportedDrawing_vertex, he]
  congr 1
  ext z
  simp only [mem_iUnion]
  exact ⟨fun ⟨v, hv, hz⟩ => ⟨v.val, hv, hz⟩, fun ⟨v, hv, hz⟩ => ⟨⟨v, hV hv⟩, hv, hz⟩⟩

private theorem supportedDrawing_agrees {V E : Type} {A : Set V} {G : Graph V E}
    (Γ : GraphDrawing G EuclideanPlane) (hG : V(G) ⊆ A) {Ω : CyclicPerm V}
    (hΩ : Ω.bar ⊆ A) {X : Set EuclideanPlane} {φ : Circle ≃ₜ X}
    (h : DrawingAgreesWithOArcHomeo Γ Ω X φ) :
    DrawingAgreesWithOArcHomeo (supportedDrawing Γ hG) (supportedOrder Ω hΩ) X φ :=
  ⟨fun v hv => h.1 v.val hv, fun a b c hc => h.2 a.val b.val c.val
    ((supportedOrder_clockwise hΩ [a, b, c]).mp hc)⟩

private noncomputable def supportedPresentation {V E : Type} {A : Set V} {N : Neighborhood V E}
    (D : Presentation N) (h : V(N.G) ⊆ A) : Presentation (supportedNeighborhood N h) where
  Γ := supportedDrawing D.Γ h
  Δ := D.Δ
  Δ₀ := D.Δ₀
  isClosedDisc_Δ := D.isClosedDisc_Δ
  Δ₀_subset_Δ := D.Δ₀_subset_Δ
  U_subset := D.U_subset
  mem_bd_Δ_iff v hv := D.mem_bd_Δ_iff v.val hv
  mem_bd_Δ₀_iff v hv := D.mem_bd_Δ₀_iff v.val hv
  agrees_Δ := by
    obtain ⟨φ, hφ, hag⟩ := D.agrees_Δ
    exact ⟨φ, hφ, supportedDrawing_agrees D.Γ h (N.bar_subset.trans h) hag⟩
  agrees_Δ₀ := by
    rcases D.agrees_Δ₀ with ⟨hΔ, hbar⟩ | ⟨hΔ, φ, hφ, hag⟩
    · exact Or.inl ⟨hΔ, show Subtype.val ⁻¹' N.Ω₀.bar = ∅ by rw [hbar, preimage_empty]⟩
    · exact Or.inr ⟨hΔ, φ, hφ, supportedDrawing_agrees D.Γ h (N.bar₀_subset.trans h) hag⟩

private theorem supportedGraph_circuit {V E : Type} {A : Set V} {G C : Graph V E}
    (h : IsGraphCircuit G C) (hG : V(G) ⊆ A) :
    IsGraphCircuit (supportedGraph A G) (supportedGraph A C) := by
  obtain ⟨hle, a, W, ⟨hnd, hne⟩, hp, hV, hE⟩ := h
  have hC : V(C) ⊆ A := hle.vertexSet_mono.trans hG
  let a' : A := ⟨a, hC (hV.symm ▸ (show a ∈ {x | x ∈ W.support} from W.start_mem_support))⟩
  have hr := relabel_supportedGraph hC
  generalize hS : supportedGraph A C = C' at hr ⊢
  subst C
  obtain ⟨b', hb', W', hs, he⟩ := exists_walk_of_relabelWalk (vertexIn A)
    (Function.Embedding.refl E) (u := a') W
  obtain rfl : b' = a' := Subtype.ext hb'
  rw [← hs, ← List.map_tail, List.nodup_map_iff (vertexIn A).injective] at hnd
  rw [← he, List.nodup_map_iff (Function.Embedding.refl E).injective] at hne
  rw [GraphWalk.length, ← he, List.length_map] at hp
  refine ⟨hS ▸ supportedGraph_mono (A := A) hle, a', W', ⟨hnd, hne⟩, hp, ?_, ?_⟩
  · rw [vertexSet_relabelGraph, ← hs] at hV
    ext x
    exact (vertexIn A).injective.mem_set_image.symm.trans
      ((Set.ext_iff.mp hV (vertexIn A x)).trans (by simp))
  · rw [edgeSet_relabelGraph, ← he] at hE
    simpa only [show (Function.Embedding.refl E : E → E) = id from rfl,
      List.map_id, image_id] using hE

private theorem supportedGraph_union {V E : Type} {A : Set V} {G H J : Graph V E}
    (hH : H ≤ G) (hJ : J ≤ G) (hG : V(G) ⊆ A) :
    supportedGraph A (subgraphUnion G H J) =
      subgraphUnion (supportedGraph A G) (supportedGraph A H) (supportedGraph A J) := by
  apply relabelGraph_injective (vertexIn A) (Function.Embedding.refl E)
  dsimp only
  rw [relabelGraph_subgraphUnion, relabel_supportedGraph hG,
    relabel_supportedGraph (hH.vertexSet_mono.trans hG), relabel_supportedGraph (hJ.vertexSet_mono.trans hG),
    relabel_supportedGraph ((subgraphUnion_le hH hJ).vertexSet_mono.trans hG)]

private theorem supportedSociety_nested {V E : Type} {A : Set V} {S : Society V E}
    (hS : V(S.G) ⊆ A) {s : ℕ} (h : IsNestedSociety S s) :
    IsNestedSociety (supportedSociety S hS) s := by
  obtain ⟨U, N, ⟨hU, hN, hu, hΩ, hΩ₀, hi, _⟩, D, C, hΔ, hc, hd, K, hK, hKs, hKm⟩ := h
  let N' := supportedNeighborhood N (hN.vertexSet_mono.trans hS)
  let D' := supportedPresentation D (hN.vertexSet_mono.trans hS)
  refine ⟨supportedSociety U (hU.vertexSet_mono.trans hS), N',
    ⟨supportedGraph_mono hU, supportedGraph_mono hN,
      (supportedGraph_union hU hN hS).symm.trans (congrArg _ hu), ?_, ?_, ?_, ?_⟩,
    D', supportedGraph A ∘ C, hΔ, fun i => supportedGraph_circuit (hc i) (hN.vertexSet_mono.trans hS),
    fun _ _ h => Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp (hd h) hx hy),
    K, fun i => ⟨(hK i).1, (hK i).2.trans (supportedDrawing_subgraph D.Γ (hN.vertexSet_mono.trans hS) (hc i).1).symm⟩, hKs, hKm⟩
  · exact supportedOrder_congr (hΩ := N.bar_subset.trans (hN.vertexSet_mono.trans hS))
      (hΨ := S.bar_subset.trans hS) hΩ
  · exact supportedOrder_congr (hΩ := N.bar₀_subset.trans (hN.vertexSet_mono.trans hS))
      (hΨ := U.bar_subset.trans (hU.vertexSet_mono.trans hS)) hΩ₀
  · exact congrArg (fun X => Subtype.val ⁻¹' X) hi
  · exact ⟨D'.Γ, D'.Δ, D'.Δ₀, D'.isClosedDisc_Δ, D'.Δ₀_subset_Δ, D'.U_subset,
      D'.mem_bd_Δ_iff, D'.mem_bd_Δ₀_iff, D'.agrees_Δ, D'.agrees_Δ₀⟩


private theorem supportedGraph_path {V E : Type} {A : Set V} {G P : Graph V E}
    (hG : V(G) ⊆ A) {a b : A} (hP : IsGraphPathWithEnds G P a.val b.val) :
    IsGraphPathWithEnds (supportedGraph A G) (supportedGraph A P) a b := by
  apply isGraphPathWithEnds_of_relabelGraph (vertexIn A) (Function.Embedding.refl E)
  rwa [relabel_supportedGraph hG, relabel_supportedGraph (hP.le.vertexSet_mono.trans hG)]

private theorem supportedSociety_bump {V E : Type} {A : Set V} {S : Society V E}
    (hS : V(S.G) ⊆ A) {P : Graph V E} {a b : A} (hP : IsBump S P a.val b.val) :
    IsBump (supportedSociety S hS) (supportedGraph A P) a b := by
  refine ⟨⟨supportedGraph_path hS hP.1.1, fun h => hP.1.2.1 (congrArg Subtype.val h),
    hP.1.2.2⟩, ?_⟩
  rintro x ⟨hx, hbar⟩
  rcases hP.2 ⟨hx, hbar⟩ with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

private theorem supportedSociety_crossed_paths_or_gridlet {V E : Type} {A : Set V} {S : Society V E}
    (hS : V(S.G) ⊆ A) (h : HasThreeCrossedPaths S ∨ HasGridlet S) :
    HasThreeCrossedPaths (supportedSociety S hS) ∨ HasGridlet (supportedSociety S hS) := by
  have transfer {r : ℕ} {u v : Fin r → V} {P : Fin r → Graph V E}
      (hP : ∀ i, IsBump S (P i) (u i) (v i)) :
      ∃ a b : Fin r → A, (∀ i, (a i).val = u i ∧ (b i).val = v i) ∧
        ∀ i, IsBump (supportedSociety S hS) (supportedGraph A (P i)) (a i) (b i) := by
    let a (i : Fin r) : A := ⟨u i, hS (S.bar_subset (hP i).1.2.2.1)⟩
    let b (i : Fin r) : A := ⟨v i, hS (S.bar_subset (hP i).1.2.2.2)⟩
    exact ⟨a, b, fun _ => ⟨rfl, rfl⟩, fun i => supportedSociety_bump hS (hP i)⟩
  have cw (L : List A) (h : S.Ω.IsClockwiseSeq (L.map Subtype.val)) :
      (supportedSociety S hS).Ω.IsClockwiseSeq L :=
    (supportedOrder_clockwise (S.bar_subset.trans hS) L).mpr h
  rcases h with ⟨u, v, P, hcw, hP, hd⟩ | ⟨u, v, P, hcw, hP, hd⟩
  · obtain ⟨a, b, hab, hB⟩ := transfer hP
    refine Or.inl ⟨a, b, supportedGraph A ∘ P, cw _ ?_, hB, ?_⟩
    · simpa only [List.map_cons, List.map_nil, (hab _).1, (hab _).2] using hcw
    · intro i j hij
      exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (hd hij) hx hy
  · obtain ⟨a, b, hab, hB⟩ := transfer hP
    refine Or.inr ⟨a, b, supportedGraph A ∘ P, ?_, hB, ?_⟩
    · rcases hcw with h | h | ⟨he, h⟩
      · exact Or.inl (cw _ (by simpa only [List.map_cons, List.map_nil, (hab _).1, (hab _).2] using h))
      · exact Or.inr (Or.inl (cw _ (by
          simpa only [List.map_cons, List.map_nil, (hab _).1, (hab _).2] using h)))
      · exact Or.inr (Or.inr ⟨Subtype.ext ((hab 1).2.trans (he.trans (hab 3).1.symm)),
          cw _ (by simpa only [List.map_cons, List.map_nil, (hab _).1, (hab _).2] using h)⟩)
    · rintro i j hij w ⟨hi, hj⟩
      obtain ⟨h₁, h₂, h⟩ := hd i j hij w.val ⟨hi, hj⟩
      exact ⟨Subtype.ext (h₁.trans (hab 1).2.symm), Subtype.ext (h₂.trans (hab 3).1.symm), h⟩

private theorem supportedSociety_minor {V E F : Type} {G : SimpleGraph F} (S : Society V E)
    (h : IsMinor G (supportedSociety S (Subset.rfl : V(S.G) ⊆ V(S.G))).G.toSimpleGraph) :
    IsMinor G S.G.toSimpleGraph := by
  let S' := supportedSociety S (Subset.rfl : V(S.G) ⊆ V(S.G))
  let hom : S'.G.toSimpleGraph →g S.G.toSimpleGraph := {
    toFun := Subtype.val
    map_rel' := fun {a b} ⟨hne, e, he⟩ => ⟨fun h => hne (Subtype.ext h), e, he⟩ }
  exact h.trans ⟨MinorModel.ofHom hom Subtype.val_injective⟩

/-- The three-crossed-paths and gridlet cases on arbitrary finite society
graphs, with arbitrary ambient vertex and edge types. -/
theorem crossed_paths_or_gridlet_minor_of_nested_society :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V E : Type} (S : Society V E),
      IsNestedSociety S L → (HasThreeCrossedPaths S ∨ HasGridlet S) →
        IsMinor (clique 6) S.G.toSimpleGraph := by
  obtain ⟨L, hL, hm⟩ := crossed_paths_or_gridlet_minor_of_nested_finite_society
  refine ⟨L, hL, ?_⟩
  intro V E S hn h
  let _ : Finite V(S.G) := S.finite_V
  exact supportedSociety_minor S (hm (supportedSociety S Subset.rfl)
    (supportedSociety_nested Subset.rfl hn) (supportedSociety_crossed_paths_or_gridlet Subset.rfl h))


private theorem supportedOrder_reverse {V : Type} {A : Set V} {Ω : CyclicPerm V}
    (hΩ : Ω.bar ⊆ A) : supportedOrder Ω.reverse hΩ = (supportedOrder Ω hΩ).reverse := by
  classical
  refine cyclicPerm_ext (Ω := supportedOrder Ω.reverse hΩ) (Ω' := (supportedOrder Ω hΩ).reverse) rfl ?_
  funext x
  by_cases hx : x.val ∈ Ω.bar
  · apply Subtype.ext
    have hleft := supportedOrder_iterate (Ω := Ω.reverse) hΩ (x := x) hx 1
    have hy : ((supportedOrder Ω hΩ).invFunBar x).val ∈ Ω.bar :=
      (supportedOrder Ω hΩ).invFunBar_mem (show x ∈ (supportedOrder Ω hΩ).bar from hx)
    have hright := supportedOrder_iterate hΩ hy 1
    simp only [Function.iterate_one] at hleft hright
    change ((supportedOrder Ω.reverse hΩ).toFun x).val = Ω.invFunBar x.val at hleft
    change ((supportedOrder Ω.reverse hΩ).toFun x).val = ((supportedOrder Ω hΩ).invFunBar x).val
    rw [hleft]
    refine Ω.bijOn.injOn (Ω.invFunBar_mem hx) hy ?_
    rw [Ω.toFun_invFunBar hx, ← hright,
      (supportedOrder Ω hΩ).toFun_invFunBar (show x ∈ (supportedOrder Ω hΩ).bar from hx)]
  · have hn : ¬ ∃ y ∈ (supportedOrder Ω hΩ).bar, (supportedOrder Ω hΩ).toFun y = x := by
      rintro ⟨y, hy, rfl⟩
      exact hx ((supportedOrder Ω hΩ).bijOn.mapsTo hy)
    change (supportedOrder Ω.reverse hΩ).toFun x = (supportedOrder Ω hΩ).invFunBar x
    rw [CyclicPerm.invFunBar, dite_eq_right hn]
    dsimp only [supportedOrder]
    exact dite_eq_right (show x.val ∉ Ω.reverse.bar from hx)

private theorem supportedOrder_interval {V : Type} {A : Set V} {Ω : CyclicPerm V}
    (hΩ : Ω.bar ⊆ A) (a b : A) :
    (supportedOrder Ω hΩ).interval a b = Subtype.val ⁻¹' Ω.interval a.val b.val := by
  ext x
  change (_ ∧ _) ↔ (x.val ∈ Ω.bar \ {a.val, b.val} ∧ Ω.IsClockwise3 a.val x.val b.val)
  refine and_congr ?_ (supportedOrder_clockwise hΩ [a, x, b])
  change (x.val ∈ Ω.bar ∧ x ∉ ({a, b} : Set A)) ↔ _
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, Subtype.val_inj]

private theorem supportedOrder_closedInterval {V : Type} {A : Set V} {Ω : CyclicPerm V}
    (hΩ : Ω.bar ⊆ A) (a b : A) :
    closedSocietyInterval (supportedOrder Ω hΩ) a b =
      Subtype.val ⁻¹' closedSocietyInterval Ω a.val b.val := by
  rw [closedSocietyInterval, supportedOrder_interval, closedSocietyInterval, preimage_union]
  congr 1
  ext x
  simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, Subtype.val_inj]

private theorem supported_pair {V : Type} {A : Set V} {x a b : A} :
    x ∈ ({a, b} : Set A) ↔ x.val ∈ ({a.val, b.val} : Set V) := by
  simp only [mem_insert_iff, mem_singleton_iff, Subtype.val_inj]

private theorem supported_triple {V : Type} {A : Set V} {x a b c : A} :
    x ∈ ({a, b, c} : Set A) ↔ x.val ∈ ({a.val, b.val, c.val} : Set V) := by
  simp only [mem_insert_iff, mem_singleton_iff, Subtype.val_inj]

private theorem supportedOrientedDoublecross {V E : Type} {A : Set V} {S : Society V E}
    (hS : V(S.G) ⊆ A) {whole : Bool} (h : HasSeparatedDoublecrossOrientedWith S whole) :
    HasSeparatedDoublecrossOrientedWith (supportedSociety S hS) whole := by
  obtain ⟨Ω, u, v, P, Q, a, b, hΩ, hcw, hP, hd, hQ, ha, hb, hi⟩ := h
  have hΩA : Ω.bar ⊆ A := by
    rcases hΩ with rfl | rfl <;> exact S.bar_subset.trans hS
  let u' (i : Fin 4) : A := ⟨u i, hS (S.bar_subset (hP i).1.2.2.1)⟩
  let v' (i : Fin 4) : A := ⟨v i, hS (S.bar_subset (hP i).1.2.2.2)⟩
  let a' : A := ⟨a, hS (hQ.le.vertexSet_mono hQ.left_mem)⟩
  let b' : A := ⟨b, hS (hQ.le.vertexSet_mono hQ.right_mem)⟩
  refine ⟨supportedOrder Ω hΩA, u', v', supportedGraph A ∘ P, supportedGraph A Q, a', b',
    ?_, (supportedOrder_clockwise hΩA _).mpr hcw, fun i => supportedSociety_bump hS (hP i),
    fun _ _ h => Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp (hd h) hx hy),
    supportedGraph_path hS hQ, ?_, ?_, ?_⟩
  · rcases hΩ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (supportedOrder_reverse _)
  · rw [supportedOrder_closedInterval]
    exact ⟨ha.1, fun he => ha.2 (supported_triple.mp he)⟩
  · rw [supportedOrder_closedInterval]
    exact ⟨hb.1, fun he => hb.2 (supported_triple.mp he)⟩
  · refine Set.disjoint_left.mpr ?_
    intro x hx hm
    obtain ⟨j, hj⟩ := mem_iUnion.mp hm
    refine Set.disjoint_left.mp hi ?_ (mem_iUnion.mpr ⟨j, hj⟩)
    cases whole
    · exact ⟨hx.1, fun he => hx.2 (supported_pair.mpr he)⟩
    · exact hx

/-- A separated doublecross whose connector has one endpoint on each
of the two designated bumps. The connector interior avoids all bumps. -/
def HasJoinedBumpSeparatedDoublecross {V E : Type} (S : Society V E) : Prop :=
  ∃ (Ω : CyclicPerm V) (u v : Fin 4 → V) (P : Fin 4 → Graph V E) (Q : Graph V E) (a b : V),
    (Ω = S.Ω ∨ Ω = S.Ω.reverse) ∧
    Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3] ∧
    (∀ i, IsBump S (P i) (u i) (v i)) ∧
    Pairwise (fun i j => Disjoint V(P i) V(P j)) ∧
    IsGraphPathWithEnds S.G Q a b ∧ a ∈ V(P 0) ∧ b ∈ V(P 2) ∧
    Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i))

private theorem supportedJoinedDoublecross {V E : Type} {A : Set V} {S : Society V E}
    (hS : V(S.G) ⊆ A) (h : HasJoinedBumpSeparatedDoublecross S) :
    HasJoinedBumpSeparatedDoublecross (supportedSociety S hS) := by
  obtain ⟨Ω, u, v, P, Q, a, b, hΩ, hcw, hP, hd, hQ, ha, hb, hi⟩ := h
  have hΩA : Ω.bar ⊆ A := by
    rcases hΩ with rfl | rfl <;> exact S.bar_subset.trans hS
  let u' (i : Fin 4) : A := ⟨u i, hS (S.bar_subset (hP i).1.2.2.1)⟩
  let v' (i : Fin 4) : A := ⟨v i, hS (S.bar_subset (hP i).1.2.2.2)⟩
  let a' : A := ⟨a, hS (hQ.le.vertexSet_mono hQ.left_mem)⟩
  let b' : A := ⟨b, hS (hQ.le.vertexSet_mono hQ.right_mem)⟩
  refine ⟨supportedOrder Ω hΩA, u', v', supportedGraph A ∘ P, supportedGraph A Q, a', b',
    ?_, (supportedOrder_clockwise hΩA _).mpr hcw, fun i => supportedSociety_bump hS (hP i),
    fun _ _ h => Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp (hd h) hx hy),
    supportedGraph_path hS hQ, ha, hb, ?_⟩
  · rcases hΩ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (supportedOrder_reverse _)
  · refine Set.disjoint_left.mpr ?_
    intro x hx hm
    obtain ⟨j, hj⟩ := mem_iUnion.mp hm
    exact Set.disjoint_left.mp hi ⟨hx.1, fun he => hx.2 (supported_pair.mpr he)⟩
      (mem_iUnion.mpr ⟨j, hj⟩)

private theorem separated_doublecross_order_crosses {V E : Type} {S : Society V E}
    {Ω : CyclicPerm V} {u v : Fin 4 → V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3]) :
    S.Ω.Crosses (u 0) (v 0) (u 1) (v 1) := by
  have hc : Ω.Crosses (u 0) (v 0) (u 1) (v 1) := Or.inl (hcw.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  rcases hΩ with rfl | rfl
  · exact hc
  · exact crosses_reverse_iff.mp hc

/-- The joined doublecross keeps its incidences under restriction to
the finite vertex support and simplification of the edge names. -/
theorem joined_doublecross_minor_transfer {s : ℕ}
    (hm : ∀ {W : Type} [Finite W] {G : SimpleGraph W} (T : Society W (Sym2 W)),
      T.G ≤ Graph.ofSimpleGraph G → IsNestedSociety T s → HasJoinedBumpSeparatedDoublecross T →
        IsMinor (clique 6) G) :
    ∀ {V E : Type} (S : Society V E), IsNestedSociety S (s + 2) →
      HasJoinedBumpSeparatedDoublecross S → IsMinor (clique 6) S.G.toSimpleGraph := by
  intro V E S hn h
  let _ : Finite V(S.G) := S.finite_V
  let S' := supportedSociety S (Subset.rfl : V(S.G) ⊆ V(S.G))
  have hn' : IsNestedSociety S' (s + 2) := supportedSociety_nested Subset.rfl hn
  have h' : HasJoinedBumpSeparatedDoublecross S' := supportedJoinedDoublecross Subset.rfl h
  obtain ⟨Ω, u, v, P, Q, a, b, hΩ, hcw, hP, hd, hQ, ha, hb, hi⟩ := h'
  have hs := simpleSociety_nested_of_crossed_bumps hn' (hP 0) (hP 1) (hd (by decide))
    (separated_doublecross_order_crosses hΩ hcw)
  have hc : HasJoinedBumpSeparatedDoublecross (simpleSociety S') :=
    ⟨Ω, u, v, simpleSocietyGraph ∘ P, simpleSocietyGraph Q, a, b, hΩ, hcw,
      fun i => ⟨⟨simpleSocietyGraph_path (hP i).1.1, (hP i).1.2⟩, (hP i).2⟩,
      hd, simpleSocietyGraph_path hQ, ha, hb, hi⟩
  apply supportedSociety_minor S
  apply minor_toSimpleGraph_of_adj (hm (simpleSociety S') (simpleSocietyGraph_le S'.G) hs hc)
  · intro i
    exact ⟨i + 1, (by decide : ∀ i : Fin 6, i ≠ i + 1) i⟩
  · exact fun {_ _} h => h.2

/-- A separated doublecross whose connector joins the first bump to
the open gap before the next crossed pair. -/
def HasMixedOuterGapSeparatedDoublecross {V E : Type} (S : Society V E) : Prop :=
  ∃ (Ω : CyclicPerm V) (u v : Fin 4 → V) (P : Fin 4 → Graph V E) (Q : Graph V E) (a b : V),
    (Ω = S.Ω ∨ Ω = S.Ω.reverse) ∧
    Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3] ∧
    (∀ i, IsBump S (P i) (u i) (v i)) ∧
    Pairwise (fun i j => Disjoint V(P i) V(P j)) ∧
    IsGraphPathWithEnds S.G Q a b ∧ a ∈ V(P 0) ∧ b ∈ Ω.interval (v 1) (u 2) ∧
    Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i))

private theorem supportedMixedOuterGapDoublecross {V E : Type} {A : Set V} {S : Society V E}
    (hS : V(S.G) ⊆ A) (h : HasMixedOuterGapSeparatedDoublecross S) :
    HasMixedOuterGapSeparatedDoublecross (supportedSociety S hS) := by
  obtain ⟨Ω, u, v, P, Q, a, b, hΩ, hcw, hP, hd, hQ, ha, hb, hi⟩ := h
  have hΩA : Ω.bar ⊆ A := by
    rcases hΩ with rfl | rfl <;> exact S.bar_subset.trans hS
  let u' (i : Fin 4) : A := ⟨u i, hS (S.bar_subset (hP i).1.2.2.1)⟩
  let v' (i : Fin 4) : A := ⟨v i, hS (S.bar_subset (hP i).1.2.2.2)⟩
  let a' : A := ⟨a, hS (hQ.le.vertexSet_mono hQ.left_mem)⟩
  let b' : A := ⟨b, hS (hQ.le.vertexSet_mono hQ.right_mem)⟩
  refine ⟨supportedOrder Ω hΩA, u', v', supportedGraph A ∘ P, supportedGraph A Q, a', b',
    ?_, (supportedOrder_clockwise hΩA _).mpr hcw, fun i => supportedSociety_bump hS (hP i),
    fun _ _ h => Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp (hd h) hx hy),
    supportedGraph_path hS hQ, ha, ?_, ?_⟩
  · rcases hΩ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (supportedOrder_reverse _)
  · rw [supportedOrder_interval]
    exact hb
  · refine Set.disjoint_left.mpr ?_
    intro x hx hm
    obtain ⟨j, hj⟩ := mem_iUnion.mp hm
    exact Set.disjoint_left.mp hi ⟨hx.1, fun he => hx.2 (supported_pair.mpr he)⟩
      (mem_iUnion.mpr ⟨j, hj⟩)

/-- Restriction to the finite vertex support preserves the free
connector end in its specified open interval. -/
theorem mixed_outer_gap_doublecross_minor_transfer {s : ℕ}
    (hm : ∀ {W : Type} [Finite W] {G : SimpleGraph W} (T : Society W (Sym2 W)),
      T.G ≤ Graph.ofSimpleGraph G → IsNestedSociety T s → HasMixedOuterGapSeparatedDoublecross T →
        IsMinor (clique 6) G) :
    ∀ {V E : Type} (S : Society V E), IsNestedSociety S (s + 2) →
      HasMixedOuterGapSeparatedDoublecross S → IsMinor (clique 6) S.G.toSimpleGraph := by
  intro V E S hn h
  let _ : Finite V(S.G) := S.finite_V
  let S' := supportedSociety S (Subset.rfl : V(S.G) ⊆ V(S.G))
  have hn' : IsNestedSociety S' (s + 2) := supportedSociety_nested Subset.rfl hn
  have h' : HasMixedOuterGapSeparatedDoublecross S' := supportedMixedOuterGapDoublecross Subset.rfl h
  obtain ⟨Ω, u, v, P, Q, a, b, hΩ, hcw, hP, hd, hQ, ha, hb, hi⟩ := h'
  have hs := simpleSociety_nested_of_crossed_bumps hn' (hP 0) (hP 1) (hd (by decide))
    (separated_doublecross_order_crosses hΩ hcw)
  have hc : HasMixedOuterGapSeparatedDoublecross (simpleSociety S') :=
    ⟨Ω, u, v, simpleSocietyGraph ∘ P, simpleSocietyGraph Q, a, b, hΩ, hcw,
      fun i => ⟨⟨simpleSocietyGraph_path (hP i).1.1, (hP i).1.2⟩, (hP i).2⟩,
      hd, simpleSocietyGraph_path hQ, ha, hb, hi⟩
  apply supportedSociety_minor S
  apply minor_toSimpleGraph_of_adj (hm (simpleSociety S') (simpleSocietyGraph_le S'.G) hs hc)
  · intro i
    exact ⟨i + 1, (by decide : ∀ i : Fin 6, i ≠ i + 1) i⟩
  · exact fun {_ _} h => h.2

private theorem supportedTurtleNeck {V E : Type} {A : Set V} {S : Society V E}
    (hS : V(S.G) ⊆ A) {L : Graph V E} {u v : A} {Z : Set V}
    (h : IsTurtleNeck S u.val v.val L Z) :
    IsTurtleNeck (supportedSociety S hS) u v (supportedGraph A L) (Subtype.val ⁻¹' Z) := by
  classical
  rcases h with ⟨h, rfl⟩ | ⟨x, y, P, Q, hx, hy, hp, hq, hd, rfl, hZ⟩
  · exact Or.inl ⟨supportedSociety_bump hS h, preimage_empty⟩
  · let x' : A := ⟨x, hS (S.bar_subset hp.1.2.2.2)⟩
    let y' : A := ⟨y, hS (S.bar_subset hq.1.2.2.2)⟩
    have hΩ := S.bar_subset.trans hS
    refine Or.inr ⟨x', y', supportedGraph A P, supportedGraph A Q, ?_, ?_,
      supportedSociety_bump hS hp, supportedSociety_bump hS hq, ?_,
      supportedGraph_union hp.1.1.le hq.1.1.le hS, ?_⟩
    · exact (Set.ext_iff.mp (supportedOrder_closedInterval hΩ u v) x').mpr hx
    · exact (Set.ext_iff.mp (supportedOrder_closedInterval hΩ u v) y').mpr hy
    · intro w hw
      have hh := hd hw
      exact ⟨supported_pair.mpr hh.1, supported_pair.mpr hh.2⟩
    · have he : x' = y' ↔ x = y := Subtype.val_inj.symm
      have ht : (supportedOrder S.Ω hΩ).IsClockwise3 u x' y' ∨ x' = u ∨ y' = v ↔
          S.Ω.IsClockwise3 u.val x y ∨ x = u.val ∨ y = v.val :=
        or_congr (supportedOrder_clockwise hΩ [u, x', y'])
          (or_congr Subtype.val_inj.symm Subtype.val_inj.symm)
      rw [show (supportedSociety S hS).Ω = supportedOrder S.Ω hΩ from rfl, hZ, he]
      by_cases he' : x = y
      · simp only [he', ↓reduceIte]
        ext w
        change w.val = y ↔ w = x'
        exact ⟨fun h => Subtype.ext (h.trans he'.symm), fun h => (congrArg Subtype.val h).trans he'⟩
      · simp only [he', ↓reduceIte, ht, supportedOrder_closedInterval]
        split <;> rfl

private theorem supportedTurtle {V E : Type} {A : Set V} {S : Society V E} {disjointBodies : Bool}
    (hS : V(S.G) ⊆ A) (h : HasTurtleWith S disjointBodies) :
    HasTurtleWith (supportedSociety S hS) disjointBodies := by
  obtain ⟨u, v, P, L, Z, a, b, Q, hcw, hp₀, hp₁, hL, hd, hd₀, hd₁, hb, hbmem, hn₀, hn₁, hQ⟩ := h
  have hbody (i : Fin 2) : a i ∈ S.Ω.interval (u 2) (v 2) \ Z ∧
      IsGraphPathWithEnds S.G (Q i) (a i) (b i) ∧
      Disjoint (V(Q i) \ {a i, b i}) (V(P 0) ∪ V(P 1) ∪ V(L) ∪ S.Ω.bar) := by
    cases disjointBodies
    · exact hQ i
    · exact hQ.1 i
  have hΩ := S.bar_subset.trans hS
  let u' (i : Fin 3) : A := ⟨u i, hΩ (hcw.2.1 _ (by fin_cases i <;> simp))⟩
  let v' (i : Fin 3) : A := ⟨v i, hΩ (hcw.2.1 _ (by fin_cases i <;> simp))⟩
  let a' (i : Fin 2) : A := ⟨a i, hS ((hbody i).2.1.le.vertexSet_mono (hbody i).2.1.left_mem)⟩
  let b' (i : Fin 2) : A := ⟨b i, hS ((hbody i).2.1.le.vertexSet_mono (hbody i).2.1.right_mem)⟩
  have d {X Y : Set V} (h : Disjoint X Y) : Disjoint (Subtype.val ⁻¹' X : Set A) (Subtype.val ⁻¹' Y) :=
    Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp h hx hy)
  have prime {X : Set V} (hx : ¬ ({b 0, b 1} : Set V) ⊆ X) :
      ¬ ({b' 0, b' 1} : Set A) ⊆ Subtype.val ⁻¹' X :=
    fun h => hx (by
      rintro _ (rfl | rfl)
      · exact h (Or.inl rfl)
      · exact h (Or.inr rfl))
  refine ⟨u', v', supportedGraph A ∘ P, supportedGraph A L, Subtype.val ⁻¹' Z,
    a', b', supportedGraph A ∘ Q, (supportedOrder_clockwise hΩ _).mpr hcw,
    supportedSociety_bump hS hp₀, supportedSociety_bump hS hp₁, supportedTurtleNeck hS hL,
    d hd, d hd₀, d hd₁, fun h => hb (congrArg Subtype.val h), ?_, ?_, ?_, ?_⟩
  · intro i
    rw [show (supportedSociety S hS).Ω = supportedOrder S.Ω hΩ from rfl,
      supportedOrder_closedInterval]
    exact ⟨(hbmem i).1, fun h => (hbmem i).2 (supported_pair.mp h)⟩
  · rw [show (supportedSociety S hS).Ω = supportedOrder S.Ω hΩ from rfl,
      supportedOrder_closedInterval]
    exact prime hn₀
  · rw [show (supportedSociety S hS).Ω = supportedOrder S.Ω hΩ from rfl,
      supportedOrder_closedInterval]
    exact prime hn₁
  · cases disjointBodies <;> simp only [Bool.false_eq_true, ↓reduceIte] at hQ ⊢
    case' true => refine ⟨?_, d hQ.2⟩
    all_goals
      intro i
      refine ⟨?_, supportedGraph_path hS (hbody i).2.1, ?_⟩
      · rw [show (supportedSociety S hS).Ω = supportedOrder S.Ω hΩ from rfl, supportedOrder_interval]
        exact (hbody i).1
      · refine Set.disjoint_left.mpr (fun x hx hmember => ?_)
        exact Set.disjoint_left.mp (hbody i).2.2 ⟨hx.1, fun he => hx.2 (supported_pair.mpr he)⟩ hmember

private theorem supportedOrientedObstruction {V E : Type} {A : Set V} {S : Society V E}
    (hS : V(S.G) ⊆ A) (h : HasSocietyObstructionOriented S) :
    HasSocietyObstructionOriented (supportedSociety S hS) := by
  rcases h with h | h | h | h
  · exact Or.inl (supportedTurtle hS h)
  · exact (supportedSociety_crossed_paths_or_gridlet hS (Or.inl h)).elim
      (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h)))
  · exact (supportedSociety_crossed_paths_or_gridlet hS (Or.inr h)).elim
      (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (supportedOrientedDoublecross hS h)))

/-- A minor theorem for the four oriented obstructions on finite
simple edge-labelled societies gives the same theorem for arbitrary
societies, with two additional rings. -/
theorem oriented_obstruction_minor_transfer {s : ℕ}
    (hm : ∀ {W : Type} [Finite W] {G : SimpleGraph W} (T : Society W (Sym2 W)),
      T.G ≤ Graph.ofSimpleGraph G → IsNestedSociety T s → HasSocietyObstructionOriented T →
        IsMinor (clique 6) T.G.toSimpleGraph) :
    ∀ {V E : Type} (S : Society V E), IsNestedSociety S (s + 2) →
      HasSocietyObstructionOriented S → IsMinor (clique 6) S.G.toSimpleGraph := by
  intro V E S hn h
  let _ : Finite V(S.G) := S.finite_V
  let S' := supportedSociety S (Subset.rfl : V(S.G) ⊆ V(S.G))
  have hn' : IsNestedSociety S' (s + 2) := supportedSociety_nested Subset.rfl hn
  have h' : HasSocietyObstructionOriented S' := supportedOrientedObstruction Subset.rfl h
  apply supportedSociety_minor S
  have hminor := hm (simpleSociety S') (simpleSocietyGraph_le S'.G)
    (simpleSociety_nested_of_oriented_obstruction hn' h')
    (society_obstruction_oriented_simpleSociety h')
  change IsMinor (clique 6) (simpleSocietyGraph S'.G).toSimpleGraph at hminor
  rwa [simpleSocietyGraph_toSimpleGraph] at hminor

/-- A turtle minor theorem on finite simple edge-labelled societies
lifts to every society with two additional rings. -/
theorem turtle_minor_transfer {s : ℕ}
    (hm : ∀ {W : Type} [Finite W] {G : SimpleGraph W} (T : Society W (Sym2 W)),
      T.G ≤ Graph.ofSimpleGraph G → IsNestedSociety T s → HasTurtle T →
        IsMinor (clique 6) T.G.toSimpleGraph) :
    ∀ {V E : Type} (S : Society V E), IsNestedSociety S (s + 2) →
      HasTurtle S → IsMinor (clique 6) S.G.toSimpleGraph := by
  intro V E S hn h
  let _ : Finite V(S.G) := S.finite_V
  let S' := supportedSociety S (Subset.rfl : V(S.G) ⊆ V(S.G))
  have hn' : IsNestedSociety S' (s + 2) := supportedSociety_nested Subset.rfl hn
  have h' : HasTurtle S' := supportedTurtle Subset.rfl h
  have hminor := hm (simpleSociety S') (simpleSocietyGraph_le S'.G)
    (simpleSociety_nested_of_oriented_obstruction hn' (Or.inl h')) (turtle_simpleSociety h')
  apply supportedSociety_minor S
  change IsMinor (clique 6) (simpleSocietyGraph S'.G).toSimpleGraph at hminor
  rwa [simpleSocietyGraph_toSimpleGraph] at hminor

/-- The separated doublecross with a disjoint connector forces a
`K₆` minor in an arbitrary sufficiently nested society. -/
theorem separated_doublecross_disjoint_connector_minor_of_nested_society :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V E : Type} (S : Society V E),
      IsNestedSociety S L → HasSeparatedDoublecrossOrientedDisjoint S →
        IsMinor (clique 6) S.G.toSimpleGraph := by
  obtain ⟨s, _, hm⟩ := separated_doublecross_disjoint_connector_minor_of_deep_nest
  refine ⟨s + 2, by omega, ?_⟩
  intro V E S hn h
  let _ : Finite V(S.G) := S.finite_V
  let S' := supportedSociety S (Subset.rfl : V(S.G) ⊆ V(S.G))
  have hn' : IsNestedSociety S' (s + 2) := supportedSociety_nested Subset.rfl hn
  have h' : HasSeparatedDoublecrossOrientedDisjoint S' := supportedOrientedDoublecross Subset.rfl h
  have hs := simpleSociety_nested_of_oriented_obstruction hn' (Or.inr (Or.inr (Or.inr
    (hasSeparatedDoublecrossOriented_of_disjoint h'))))
  obtain ⟨U, N, hUN, D, C, _, hnest⟩ := hs
  obtain ⟨T, hcomp, _⟩ := hUN.exists_composition
  have hminor := hm le_rfl (simpleSocietyGraph_le S'.G) hcomp ⟨D, C, hnest⟩
    (separated_doublecross_simpleSociety h')
  apply supportedSociety_minor S
  exact minor_toSimpleGraph_of_adj hminor (by
    intro i
    exact ⟨i + 1, (by decide : ∀ i : Fin 6, i ≠ i + 1) i⟩) (fun {_ _} h => h.2)

/-- A turtle with vertex-disjoint bodies forces a `K₆` minor in any
sufficiently nested society, for both possible neck types. -/
theorem turtle_disjoint_bodies_minor_of_nested_society :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V E : Type} (S : Society V E),
      IsNestedSociety S L → HasDisjointBodyTurtle S → IsMinor (clique 6) S.G.toSimpleGraph := by
  obtain ⟨s, _, hm⟩ := turtle_disjoint_bodies_minor_of_deep_nest
  refine ⟨s + 2, by omega, ?_⟩
  intro V E S hn h
  let _ : Finite V(S.G) := S.finite_V
  let S' := supportedSociety S (Subset.rfl : V(S.G) ⊆ V(S.G))
  have hn' : IsNestedSociety S' (s + 2) := supportedSociety_nested Subset.rfl hn
  have h' : HasDisjointBodyTurtle S' := supportedTurtle Subset.rfl h
  have hs := simpleSociety_nested_of_oriented_obstruction hn' (Or.inl (hasTurtle_of_disjoint_bodies h'))
  obtain ⟨U, N, hUN, D, C, _, hnest⟩ := hs
  obtain ⟨T, hcomp, _⟩ := hUN.exists_composition
  obtain ⟨u, v, P, K, Z, a, b, Q, hcw, hP₀, hP₁, hneck, hPd, hP₀K, hP₁K, _, hb, hbl, hbr, hQ, hQd⟩ :=
    turtle_simpleSociety h'
  have hP (i : Fin 2) : IsBump (simpleSociety S') (P i) (u i.castSucc) (v i.castSucc) := by
    fin_cases i
    · exact hP₀
    · exact hP₁
  have hPK (i : Fin 2) : Disjoint V(P i) V(K) := by
    fin_cases i
    · exact hP₀K
    · exact hP₁K
  have hminor := hm le_rfl (simpleSocietyGraph_le S'.G) hcomp ⟨D, C, hnest⟩
    ⟨u, v, P, Q, K, Z, a, b, hcw, hP, hneck, hPd, hPK, hb, hbl, hbr, hQ, hQd⟩
  apply supportedSociety_minor S
  exact minor_toSimpleGraph_of_adj hminor (by
    intro i
    exact ⟨i + 1, (by decide : ∀ i : Fin 6, i ≠ i + 1) i⟩) (fun {_ _} h => h.2)

end Paper2.ExtLinkages
