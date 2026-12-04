module

public import Paper2.Join
import GraphMinor.GM01.Basic
import GraphMinor.GM05.GraphDrawingMinor
import GraphMinor.GM11.PerimeterPull
import GraphMinor.GM11.Section4c
import GraphMinor.GM16.EmbeddedLineGraphDrawing
import GraphMinor.LRPlanarity.ExteriorK5
import GraphMinor.Planar.Defs
import GraphMinor.Surface.SurfacePull

/-! The planar direction of Wagner's theorem, between the two graph representations
used here. The sphere-drawing and contraction theorems are from GraphMinor. -/

@[expose] public section

namespace Paper2

open SimpleGraph GraphMinor GraphMinor.Surface Set Function Topology

private theorem simpleDrawing {V : Type} [Finite V] {G : SimpleGraph V}
    (h : IsPlanar G) : GraphMinor.IsPlanar (Graph.ofSimpleGraph G) := by
  obtain ⟨d⟩ := h
  apply GraphMinor.IsPlanar.of_plane_openEmbedding
  intro S _ _ j hj
  let E : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  let L : Sym2 V → Set ℂ := Sym2.lift ⟨fun u v => d.line u v, d.line_comm⟩
  obtain ⟨Γ, -, -, -⟩ := GM16.exists_graphDrawing_of_embedded_lines (Graph.ofSimpleGraph G)
    finite_univ (Set.toFinite _) d.pt d.injOn L (fun _ _ hloop => G.irrefl (G.mem_edgeSet.1
      (show s(_, _) ∈ G.edgeSet from hloop.1 ▸ hloop.2)))
    (fun e _ a b hab => by
      change e = s(a, b) ∧ e ∈ G.edgeSet at hab
      obtain ⟨rfl, he⟩ := hab
      exact d.isLine a trivial b trivial (G.mem_edgeSet.1 he))
    (fun e he v _ hl => by
      induction e using Sym2.ind with
      | h a b =>
        have hadj : G.Adj a b := G.mem_edgeSet.1 he
        have hlink : (Graph.ofSimpleGraph G).IsLink s(a, b) a b := ⟨rfl, he⟩
        rcases d.avoid a trivial b trivial hadj v trivial hl with hv | hv
        · exact hv.symm ▸ hlink.inc_left
        · exact hv.symm ▸ hlink.inc_right)
    (by
      intro e he f hf hef z hz
      induction e using Sym2.ind with
      | h a b =>
        induction f using Sym2.ind with
        | h c f =>
          obtain ⟨v, _, hv⟩ := d.inter a trivial b trivial c trivial f trivial
            (G.mem_edgeSet.1 he) (G.mem_edgeSet.1 hf) hef hz
          exact ⟨v, trivial, hv⟩)
    (j ∘ E) (hj.isEmbedding.comp E.isEmbedding)
  exact ⟨Γ⟩

private theorem simpleMinor {V W : Type} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)
    (M : MinorModel H G) : IsIsoMinor (Graph.ofSimpleGraph H) (Graph.ofSimpleGraph G) := by
  rw [GM01.ofSimpleGraph_eq_toGraph G]
  let U : (⊤ : SimpleGraph V).Subgraph := SimpleGraph.toSubgraph G le_top
  let B (i : W) := U.induce (M.bag i)
  refine GM01.isIsoMinor_ofSimpleGraph_of_connected_subgraphs H finite_univ B
    (fun _ => ⟨fun _ _ => trivial, fun _ _ h => h.2.2⟩) ?_ ?_ ?_
  · intro i
    let e : G.induce (M.bag i) ≃g (B i).coe := ⟨Equiv.refl _, by
      intro u v
      exact ⟨fun h => h.2.2, fun h => ⟨u.2, v.2, h⟩⟩⟩
    exact Subgraph.connected_iff'.2 ((M.connected i).map e.toHom e.surjective)
  · intro i j hij
    exact M.disjoint hij
  · intro i j hij
    obtain ⟨a, ha, b, hb, hab⟩ := M.contact hij
    exact ⟨a, ha, b, hb, hab⟩

private theorem cliqueFive_no_sphereDrawing : ¬ GraphMinor.IsPlanar (Graph.ofSimpleGraph (clique 5)) := by
  classical
  rintro ⟨_, _, S, tS, _, hSph, ⟨D⟩⟩
  let : TopologicalSpace S := tS
  have hS := (GM11.IsSphere.isClosedSurface hSph).1
  let : T2Space S := hS.2.1
  let : ConnectedSpace S := (GM11.IsSphere.isClosedSurface hSph).2
  obtain ⟨y, -, hy⟩ := GM11.exists_notMem_U (Γ := D.drawing) hS isOpen_univ univ_nonempty
  obtain ⟨e⟩ := hSph
  obtain ⟨f, hf⟩ := exists_homeomorph_onePoint (e y)
  let E := e.trans f
  let j (z : ℂ) : S := E.symm ((complexPlane z : EuclideanPlane) : OnePoint EuclideanPlane)
  have hj : IsEmbedding j := E.symm.isEmbedding.comp
    (OnePoint.isOpenEmbedding_coe.isEmbedding.comp complexPlane.toHomeomorph.isEmbedding)
  have hU : D.drawing.U ⊆ range j := by
    intro x hx
    have hn : E x ≠ OnePoint.infty := fun h => hy (E.injective (h.trans hf.symm) ▸ hx)
    cases he : E x with
    | infty => exact (hn he).elim
    | coe p =>
      refine ⟨complexPlane.symm p, ?_⟩
      dsimp only [j]
      rw [complexPlane.apply_symm_apply]
      exact E.symm_apply_eq.mpr he.symm
  let v (a : Fin 5) := D.iso.vertexEquiv ⟨a, trivial⟩
  have hv (a : Fin 5) := hU (D.drawing.V_subset_U (v a).2)
  let p (a : Fin 5) : ℂ := (hv a).choose
  have hp (a : Fin 5) : j (p a) = (v a).1 := (hv a).choose_spec
  have hp_inj : Injective p := by
    intro a b h
    have hvab : v a = v b := Subtype.ext (by rw [← hp a, ← hp b, h])
    exact congrArg Subtype.val (D.iso.vertexEquiv.injective hvab)
  let ed (a b : Fin 5) (h : a ≠ b) := D.iso.edgeEquiv ⟨s(a, b), (clique 5).mem_edgeSet.2 h⟩
  let L (a b : Fin 5) := if h : a ≠ b then j ⁻¹' closure (ed a b h).1 else ∅
  have hL {a b : Fin 5} (h : a ≠ b) : L a b = j ⁻¹' closure (ed a b h).1 := dite_eq_left h
  have hLink {a b : Fin 5} (h : a ≠ b) : D.drawing.toGraph.IsLink (ed a b h).1 (v a).1 (v b).1 :=
    (D.iso.isLink_iff ⟨s(a, b), (clique 5).mem_edgeSet.2 h⟩ ⟨a, trivial⟩ ⟨b, trivial⟩).1
      ⟨rfl, (clique 5).mem_edgeSet.2 h⟩
  have hcap {a b : Fin 5} (h : a ≠ b) :
      closure (ed a b h).1 ∩ D.drawing.V = {(v a).1, (v b).1} := (hLink h).2.2.2
  have hline {a b : Fin 5} (h : a ≠ b) : IsLineWithEnds (closure (ed a b h).1) (v a).1 (v b).1 := by
    rcases D.drawing.edge_cond _ (ed a b h).2 with ⟨x, w, _, he, hl⟩ | ⟨x, he, _⟩
    · rw [hcap h] at he
      rcases Set.pair_eq_pair_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hl
      · exact hl.symm
    · rw [hcap h] at he
      have h₁ : (v a).1 = x := mem_singleton_iff.1 (he ▸ mem_insert _ _)
      have h₂ : (v b).1 = x := mem_singleton_iff.1 (he ▸ mem_insert_of_mem _ rfl)
      exact (h (congrArg Subtype.val (D.iso.vertexEquiv.injective (Subtype.ext (h₁.trans h₂.symm))))).elim
  apply LRPlanarity.not_planeEmbedding_K5
  refine ⟨{
    pt := p
    line := L
    finite := finite_univ
    injOn := hp_inj.injOn
    line_comm := ?_
    isLine := ?_
    inter := ?_
    avoid := ?_ }⟩
  · intro a b
    by_cases h : a = b
    · rw [h]
    · have h' : b ≠ a := fun he => h he.symm
      rw [hL h, hL h']
      have he : ed a b h = ed b a h' := congrArg D.iso.edgeEquiv (Subtype.ext Sym2.eq_swap)
      rw [he]
  · intro a _ b _ hab
    rw [hL hab]
    obtain ⟨x, w, hx, hw, hl⟩ := (hline hab).pull hj
      ((D.drawing.closure_subset_U (ed a b hab).2).trans hU)
    rwa [hj.injective (hx.trans (hp a).symm), hj.injective (hw.trans (hp b).symm)] at hl
  · intro a _ b _ c _ d _ hab hcd hne z hz
    rw [hL hab, hL hcd] at hz
    have hzV : j z ∈ D.drawing.V := by
      by_contra hn
      have hx : j z ∈ (ed a b hab).1 := (D.drawing.closure_diff_V (ed a b hab).2).symm ▸ ⟨hz.1, hn⟩
      have hy : j z ∈ (ed c d hcd).1 := (D.drawing.closure_diff_V (ed c d hcd).2).symm ▸ ⟨hz.2, hn⟩
      have he := D.drawing.edge_eq_of_mem (ed a b hab).2 (ed c d hcd).2 hx hy
      exact hne (congrArg Subtype.val (D.iso.edgeEquiv.injective (Subtype.ext he)))
    have pull {x y : Fin 5} (hxy : x ≠ y) (hz' : j z ∈ closure (ed x y hxy).1) :
        ∃ w ∈ ({x, y} : Set (Fin 5)), p w = z := by
      have hz' : j z ∈ ({(v x).1, (v y).1} : Set S) := hcap hxy ▸ ⟨hz', hzV⟩
      rcases hz' with he | he
      · exact ⟨x, by simp, hj.injective ((hp x).trans he.symm)⟩
      · exact ⟨y, by simp, hj.injective ((hp y).trans he.symm)⟩
    obtain ⟨x, hx, hxp⟩ := pull hab hz.1
    obtain ⟨y, hy, hyp⟩ := pull hcd hz.2
    exact ⟨x, ⟨hx, hp_inj (hxp.trans hyp.symm) ▸ hy⟩, hxp⟩
  · intro a _ b _ hab c _ hc
    rw [hL hab] at hc
    have hc' : j (p c) ∈ ({(v a).1, (v b).1} : Set S) := hcap hab ▸
      ⟨hc, by rw [hp]; exact (v c).2⟩
    rcases hc' with h | h
    · exact Or.inl (hp_inj (hj.injective (h.trans (hp a).symm)))
    · exact Or.inr (hp_inj (hj.injective (h.trans (hp b).symm)))

theorem planar_excludes_clique_five {V : Type} [Finite V] {G : SimpleGraph V}
    (h : IsPlanar G) : ¬ IsMinor (clique 5) G := by
  rintro ⟨M⟩
  obtain ⟨_, _, S, tS, hS, hSph, ⟨D⟩⟩ := simpleDrawing h
  let : TopologicalSpace S := tS
  obtain ⟨D'⟩ := GM05.graphDrawing_isIsoMinor (GM11.IsSphere.isClosedSurface hSph).1 D
    (simpleMinor G (clique 5) M)
  exact cliqueFive_no_sphereDrawing (GraphMinor.IsPlanar.of_graphDrawing hS hSph D')

theorem planar_joinTwo_excludes_clique_seven {V : Type} [Finite V] {G : SimpleGraph V}
    (h : IsPlanar G) : ¬ HasK7Minor (joinTwo G) :=
  fun m => planar_excludes_clique_five h (k5_minor_of_k7_joinTwo m)

end Paper2
