module

public import Paper2.HighTangle.PlaneFaceSystem
public import Paper2.HighTangle.DispersedApex
import Paper2.HighTangle.CleanDiscWalks
import GraphMinor.GM11.PerimeterPull
import GraphMinor.GM11.Walks
import GraphMinor.Surface.SphereDisc
import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM14.Whitney Set SimpleGraph

variable {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}

private theorem SurfaceGraphDrawing.exists_ends (D : SurfaceGraphDrawing S G)
    {e : Set S} (he : e ∈ D.drawing.E) :
    ∃ u v : V, G.Adj u v ∧ D.drawing.toGraph.IsLink e (D.vertexPoint u) (D.vertexPoint v) := by
  obtain ⟨label, hl⟩ := D.edge.surjective ⟨e, he⟩
  obtain ⟨label, hlabel⟩ := label
  induction label using Sym2.inductionOn with
  | hf u v =>
      have he' : (D.edge ⟨s(u, v), hlabel⟩).val = e := congrArg Subtype.val hl
      exact ⟨u, v, hlabel, he' ▸ D.isLink hlabel⟩

private theorem SurfaceGraphDrawing.exists_incident [Finite V] (D : SurfaceGraphDrawing S G)
    (hc : IsKConnected 2 G) {a : S} (ha : a ∈ D.drawing.V) :
    ∃ e, D.drawing.toGraph.Inc e a := by
  obtain ⟨u, hu⟩ := D.vertex.surjective ⟨a, ha⟩
  have hn : 0 < (G.neighborSet u).ncard := by
    have := minDegree_of_connected hc u
    unfold Paper2.degree at this
    omega
  obtain ⟨v, hv⟩ := (ncard_pos (Set.toFinite _)).1 hn
  have hi : D.drawing.toGraph.Inc (D.edge ⟨s(u, v), hv⟩).val (D.vertexPoint u) :=
    ⟨D.vertexPoint v, D.isLink hv⟩
  have hpoint : D.vertexPoint u = a := congrArg Subtype.val hu
  exact ⟨_, hpoint ▸ hi⟩

private theorem SurfaceGraphDrawing.two_le_edge_boundary [Finite V]
    (D : SurfaceGraphDrawing S G) (hc : IsKConnected 2 G)
    {A : Set (Set S)} (hA : A ⊆ D.drawing.E) (hn : A.Nonempty)
    (hm : (D.drawing.E \ A).Nonempty) : 2 ≤ (bdry D.drawing.toGraph A).ncard := by
  classical
  let J := D.drawing
  let P := verts J.toGraph A
  let Q := verts J.toGraph (J.E \ A)
  have hPJ : P ⊆ J.V := fun _ ⟨_, _, hi⟩ => hi.vertex_mem
  have hQJ : Q ⊆ J.V := fun _ ⟨_, _, hi⟩ => hi.vertex_mem
  have hu : P ∪ Q = J.V := by
    refine (union_subset hPJ hQJ).antisymm ?_
    intro a ha
    obtain ⟨e, he⟩ := D.exists_incident hc ha
    by_cases ha' : e ∈ A
    · exact Or.inl ⟨e, ha', he⟩
    · exact Or.inr ⟨e, ⟨he.edge_mem, ha'⟩, he⟩
  have hfin : (P ∩ Q).Finite := J.finite_V.subset (inter_subset_left.trans hPJ)
  change 2 ≤ (P ∩ Q).ncard
  by_contra! hlt
  have notAll {E : Set (Set S)} (he : E.Nonempty) (hs : E ⊆ J.E)
      (ht : verts J.toGraph E ⊆ P ∩ Q) : False := by
    obtain ⟨e, he⟩ := he
    obtain ⟨u, v, hAdj, hL⟩ := D.exists_ends (hs he)
    have hpair : ({D.vertexPoint u, D.vertexPoint v} : Set S) ⊆ P ∩ Q := by
      rintro x (rfl | rfl)
      · exact ht ⟨e, he, D.vertexPoint v, hL⟩
      · exact ht ⟨e, he, D.vertexPoint u, hL.symm⟩
    have hcard := ncard_le_ncard hpair hfin
    rw [ncard_pair (D.vertexPoint_injective.ne hAdj.ne)] at hcard
    omega
  let X := D.vertexPoint ⁻¹' (P \ Q)
  let Y := D.vertexPoint ⁻¹' (Q \ P)
  have nonemptyPre {R : Set S} (hR : R ⊆ J.V) (hne : R.Nonempty) :
      (D.vertexPoint ⁻¹' R).Nonempty := by
    obtain ⟨a, ha⟩ := hne
    obtain ⟨v, hv⟩ := D.vertex.surjective ⟨a, hR ha⟩
    have hpoint : D.vertexPoint v = a := congrArg Subtype.val hv
    exact ⟨v, show D.vertexPoint v ∈ R from hpoint.symm ▸ ha⟩
  have hpq : ¬ P ⊆ Q := fun h => notAll hn hA (subset_inter subset_rfl h)
  have hqp : ¬ Q ⊆ P := fun h => notAll hm sdiff_subset (subset_inter h subset_rfl)
  have hX : X.Nonempty := nonemptyPre (sdiff_subset.trans hPJ) (not_subset.1 hpq)
  have hY : Y.Nonempty := nonemptyPre (sdiff_subset.trans hQJ) (not_subset.1 hqp)
  have hd : Disjoint X Y := Set.disjoint_left.2 fun _ hx hy => hx.2 hy.1
  have hno : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y := by
    intro x hx y hy e
    have hl := D.isLink e
    by_cases he : (D.edge ⟨s(x, y), e⟩).val ∈ A
    · exact hy.2 ⟨_, he, _, hl.symm⟩
    · exact hx.2 ⟨_, ⟨hl.edge_mem, he⟩, _, hl⟩
  have hmaps : D.vertexPoint '' (X ∪ Y)ᶜ ⊆ P ∩ Q := by
    rintro a ⟨u, hu', rfl⟩
    have hav : D.vertexPoint u ∈ P ∪ Q := hu.symm ▸ (D.vertex u).property
    rcases hav with h | h
    · exact ⟨h, by by_contra hn'; exact hu' (Or.inl ⟨h, hn'⟩)⟩
    · exact ⟨by by_contra hn'; exact hu' (Or.inr ⟨h, hn'⟩), h⟩
  have hcard := ncard_le_ncard hmaps hfin
  rw [ncard_image_of_injective _ D.vertexPoint_injective] at hcard
  have := hc.2 X Y hX hY hd hno
  omega

private theorem exists_face_ear {J H : Drawing S} (hs : H.IsSubdrawing J)
    (hb : ∀ A ⊆ J.E, A.Nonempty → (J.E \ A).Nonempty → 2 ≤ (bdry J.toGraph A).ncard)
    (hne : H.E.Nonempty) {e : Set S} (he : e ∈ J.E) (heH : e ∉ H.E) :
    ∃ (x y : S) (W : GraphWalk J.toGraph x y), x ≠ y ∧ W.IsSimple ∧ x ∈ H.V ∧ y ∈ H.V ∧
      (∀ e ∈ W.edges, e ∉ H.E) ∧ ∀ z ∈ W.support, z ∉ H.V ∨ z = x ∨ z = y := by
  have heM : e ∈ J.E \ H.E := ⟨he, heH⟩
  let A := cls J.toGraph H.V (J.E \ H.E) e
  have hA : A ⊆ J.E \ H.E := cls_subset heM
  have hbd : bdry J.toGraph A ⊆ H.V := bdry_cls heM fun v hv f hf hi => by
    refine ⟨hf, fun hf' => hv ?_⟩
    have hmem : v ∈ closure f ∩ J.V := ⟨mem_closure_of_inc hi, hi.vertex_mem⟩
    rw [← hs.closure_inter_V hf'] at hmem
    exact hmem.2
  obtain ⟨t, ht⟩ := hne
  have htwo := hb A (hA.trans sdiff_subset) ⟨e, mem_cls_self⟩ ⟨t, hs.2 ht, fun h => (hA h).2 ht⟩
  have hfinite := H.finite_V.subset hbd
  obtain ⟨x, hx, y, hy, hxy⟩ := (one_lt_ncard hfinite).1 (by omega : 1 < (bdry J.toGraph A).ncard)
  have hxH := hbd hx
  have hyH := hbd hy
  obtain ⟨⟨f, hf, z, hlink⟩, -⟩ := hx
  obtain ⟨⟨g, hg, hig⟩, -⟩ := hy
  obtain ⟨W, hW, hin⟩ := exists_walk_in_cls heM hf hlink (cls_trans (cls_symm hf) hg) hig
  obtain ⟨W', hsimple, hsupp, hedges⟩ := GraphMinor.GM09.exists_isSimple_subwalk W
  exact ⟨x, y, W', hxy, hsimple, hxH, hyH, fun f hf => (hA (hW f (hedges f hf))).2,
    fun z hz => hin z (hsupp z hz)⟩

private theorem faces_from_circuit [T2Space S] (hS : IsSphere S) {J C : Drawing S}
    (hsub : C.IsSubdrawing J) (hc : C.IsCircuit) :
    ∃ F, IsFaceSys J C F := by
  obtain ⟨Δ₁, Δ₂, _, hd₁, hd₂, hb₁, hb₂, hun, hint, _, _⟩ :=
    sphere_disc S hS C.U (IsCircuit.isOArc_U hc)
  refine ⟨{Δ₁, Δ₂}, ⟨hsub, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro D (rfl | rfl)
    · exact hd₁
    · exact hd₂
  · rintro D (rfl | rfl)
    · exact ⟨C, hc, ⟨fun _ h => h, fun _ h => h⟩, hb₁.symm⟩
    · exact ⟨C, hc, ⟨fun _ h => h, fun _ h => h⟩, hb₂.symm⟩
  · rintro D (rfl | rfl)
    · rw [hb₁]
      exact disjoint_sdiff_left
    · rw [hb₂]
      exact disjoint_sdiff_left
  · have hdj : Disjoint (Δ₁ \ discBd Δ₁) (Δ₂ \ discBd Δ₂) := by
      rw [Set.disjoint_left]
      rintro p ⟨h₁, h₂⟩ ⟨h₃, -⟩
      exact h₂ (by rw [hb₁, ← hint]; exact ⟨h₁, h₃⟩)
    rintro D (rfl | rfl) D' (rfl | rfl) hn
    · exact (hn rfl).elim
    · exact hdj
    · exact hdj.symm
    · exact (hn rfl).elim
  · rw [sUnion_pair]
    exact hun
  · intro v hv
    exact ⟨Δ₁, Or.inl rfl, by rw [hb₁]; exact C.V_subset_U hv⟩

/-- The face system of a drawing remains available after deleting a vertex
from a three-connected graph, by extending a drawn circuit by ears. -/
theorem SurfaceGraphDrawing.exists_faces_of_two_connected [Finite V] [T2Space S]
    (D : SurfaceGraphDrawing S G) (hS : IsSphere S) (hc : IsKConnected 2 G) :
    ∃ F, IsFaceSys D.drawing D.drawing F := by
  classical
  let J := D.drawing
  have hcl : IsClosedSurface S := (GM11.IsSphere.isClosedSurface hS).1
  let _ : Fintype V := Fintype.ofFinite V
  have hcard : 2 < Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    exact hc.1
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨a, C, hC⟩ : ∃ (a : V) (C : G.Walk a a), C.IsCycle := by
    by_contra! hforest
    have hpre : G.Preconnected := by
      intro u v
      by_contra hnv
      let A := {w | G.Reachable u w}
      have hn := hc.2 A Aᶜ ⟨u, Reachable.rfl⟩ ⟨v, hnv⟩ disjoint_compl_right
        (fun _ hwa _ hwb e => hwb (hwa.trans e.reachable))
      rw [union_compl_self, compl_univ, ncard_empty] at hn
      omega
    have hconn : G.Connected := { preconnected := hpre, nonempty := inferInstance }
    have htree : G.IsTree := ⟨hconn, fun _ c => hforest _ c⟩
    obtain ⟨v, hv⟩ := htree.exists_vert_degree_one_of_nontrivial
    have hd := minDegree_of_connected hc v
    rw [Paper2.degree, SimpleGraph.ncard_neighborSet, hv] at hd
    omega
  obtain ⟨K, hK, hKC, _, hKE⟩ := D.circuit_subdrawing hC
  obtain ⟨F, hF⟩ := faces_from_circuit hS hK hKC
  have hne : K.E.Nonempty := by
    rw [hKE]
    apply Nonempty.image
    cases C with
    | nil => exact (hC.not_nil Walk.Nil.nil).elim
    | @cons _ v _ e Q => exact ⟨s(a, v), List.mem_cons_self⟩
  have key : ∀ n : ℕ, ∀ H P, IsFaceSys J H P → H.E.Nonempty → (J.E \ H.E).ncard = n →
      ∃ Q, IsFaceSys J J Q := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro H P hP hn heq
        by_cases hall : J.E ⊆ H.E
        · have hE : H.E = J.E := hP.sub.2.antisymm hall
          have hV : H.V = J.V := hP.sub.1.antisymm fun v hv => by
            obtain ⟨e, he⟩ := D.exists_incident hc hv
            have hmem : v ∈ closure e ∩ J.V := ⟨mem_closure_of_inc he, hv⟩
            rw [← hP.sub.closure_inter_V (hall he.edge_mem)] at hmem
            exact hmem.2
          exact ⟨P, Drawing.ext_of_V_E hV hE ▸ hP⟩
        · obtain ⟨e, he, hne⟩ := Set.not_subset.1 hall
          obtain ⟨x, y, W, hxy, hw, hx, hy, hwe, hwi⟩ := exists_face_ear hP.sub
            (fun _ ha hb hd => D.two_le_edge_boundary hc ha hb hd) hn he hne
          obtain ⟨H', P', hP', hE⟩ := hP.step hcl hxy hw hx hy hwe hwi
          obtain ⟨f, hf, -⟩ := exists_edge_at_start W hxy
          have hsub : J.E \ H'.E ⊂ J.E \ H.E := by
            rw [hE]
            refine ⟨fun p hp => ⟨hp.1, fun h' => hp.2 (Or.inl h')⟩, fun hz => ?_⟩
            have hfJ := (walkDrawing_isSubdrawing J W).2 (by rw [walkDrawing_E]; exact hf)
            exact (hz ⟨hfJ, hwe f hf⟩).2 (Or.inr hf)
          exact ih _ (heq ▸ ncard_lt_ncard hsub (J.finite_edges.subset sdiff_subset))
            H' P' hP' (by rw [hE]; exact hn.mono subset_union_left) rfl
  exact key _ K F hF hne rfl

end Paper2.HighTangle
