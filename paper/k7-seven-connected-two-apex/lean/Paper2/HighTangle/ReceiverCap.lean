module

public import Paper2.HighTangle.ReceiverRuralOutcomes
public import Paper2.HighTangle.CleanDiscWallDrawing
public import Paper2.HighTangle.DrawnPaths
import GraphMinor.GM11.PaintingStars
import GraphMinor.GM16.FiniteLineGraphDrawing

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph Graph GraphMinor GraphMinor.Surface

variable {V S : Type} [TopologicalSpace S] [T2Space S] [Nonempty S] {G : SimpleGraph V}

/-- A sphere drawing with an empty open disc can be capped at any set
of literal vertices on its rim. The resulting graph is planar with
exactly one new vertex and one edge to each prescribed vertex. -/
theorem receiver_planar_cap [Finite V] (hS : IsClosedSurface S) (sphere : IsSphere S)
    (Γ : GraphDrawing (Graph.ofSimpleGraph G) S) {Δ : Set S} (disc : IsClosedDisc Δ)
    (empty : Disjoint Γ.drawing.U (interior Δ)) (B : Set V)
    (rim : ∀ v ∈ B, (SurfaceGraphDrawing.ofGraphDrawing Γ).vertexPoint v ∈ discBd Δ) :
    Paper2.IsPlanar (addExteriorVertex G B) := by
  classical
  let D := SurfaceGraphDrawing.ofGraphDrawing Γ
  let H := addExteriorVertex G B
  let J := Graph.ofSimpleGraph H
  obtain ⟨c, spoke, hc, lines, inside, separate⟩ := GM11.exists_disc_star disc
  have interior_eq : Δ \ discBd Δ = interior Δ := by
    rw [← GM14.IsClosedDisc.frontier_eq_discBd hS disc, frontier, disc.isClosed.closure_eq,
      sdiff_sdiff_cancel_left interior_subset]
  have noHub : c ∉ D.drawing.U := fun h => Set.disjoint_left.1 empty h (interior_eq ▸ hc)
  let pt : Option V → S
    | none => c
    | some x => D.vertexPoint x
  have oldPt (x : V) : D.vertexPoint x ∈ D.drawing.U := D.drawing.V_subset_U (D.vertex x).2
  have pointInj : Function.Injective pt := by
    intro a b eq
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        change c = D.vertexPoint b at eq
        exact (noHub (eq.symm ▸ oldPt b)).elim
    | some a =>
      cases b with
      | none =>
        change D.vertexPoint a = c at eq
        exact (noHub (eq ▸ oldPt a)).elim
      | some b => exact congrArg some (D.vertexPoint_injective eq)
  let innerLine (x y : V) : Set S := closure (D.edgePoint s(x, y))
  let edgeLine : Option V → Option V → Set S
    | none, none => ∅
    | none, some x | some x, none => spoke (D.vertexPoint x)
    | some x, some y => innerLine x y
  have symmetric (x y : Option V) : edgeLine x y = edgeLine y x := by
    cases x <;> cases y <;> try rfl
    rename_i x y
    change closure (D.edgePoint s(x, y)) = closure (D.edgePoint s(y, x))
    rw [Sym2.eq_swap]
  let L : Sym2 (Option V) → Set S := Sym2.lift ⟨edgeLine, symmetric⟩
  have literal {x y : V} (e : G.Adj x y) :
      innerLine x y = closure (D.edge ⟨s(x, y), e⟩).val := by
    simp only [innerLine, SurfaceGraphDrawing.edgePoint, dite_eq_left (G.mem_edgeSet.2 e)]
  have oldArc {x y : V} (e : G.Adj x y) :
      IsLineWithEnds (innerLine x y) (D.vertexPoint x) (D.vertexPoint y) := by
    rw [literal e]
    exact GM11.isLine_closure (D.edge ⟨s(x, y), e⟩).property
      (D.vertexPoint_injective.ne e.ne) (D.isLink e).2.2.2
  have oldLine {x y : V} (e : G.Adj x y) : innerLine x y ⊆ D.drawing.U := by
    rw [literal e]
    exact D.drawing.closure_subset_U (D.edge ⟨s(x, y), e⟩).property
  have onlyTip {x : V} (hx : x ∈ B) {z : S} (hz : z ∈ spoke (D.vertexPoint x))
      (drawn : z ∈ D.drawing.U) : z = D.vertexPoint x := by
    by_contra distinct
    exact Set.disjoint_left.1 empty drawn (interior_eq ▸ inside _ (rim x hx) ⟨hz, distinct⟩)
  have arc {x y : Option V} (e : H.Adj x y) :
      IsLineWithEnds (edgeLine x y) (pt x) (pt y) := by
    cases x with
    | none =>
      cases y with
      | none => exact (H.irrefl e).elim
      | some y => exact lines _ (rim y e)
    | some x =>
      cases y with
      | none => exact (lines _ (rim x e)).symm
      | some y => exact oldArc e
  have ends {x y z : Option V} (e : H.Adj x y) (hz : pt z ∈ edgeLine x y) :
      z = x ∨ z = y := by
    cases x with
    | none =>
      cases y with
      | none => exact (H.irrefl e).elim
      | some y =>
        cases z with
        | none => exact Or.inl rfl
        | some z => exact Or.inr (congrArg some (D.vertexPoint_injective (onlyTip e hz (oldPt z))))
    | some x =>
      cases y with
      | none =>
        cases z with
        | none => exact Or.inr rfl
        | some z => exact Or.inl (congrArg some (D.vertexPoint_injective (onlyTip e hz (oldPt z))))
      | some y =>
        rw [show edgeLine (some x) (some y) = innerLine x y from rfl, literal (show G.Adj x y from e)] at hz
        cases z with
        | none => exact (noHub (D.drawing.closure_subset_U (D.edge ⟨s(x, y), e⟩).2 hz)).elim
        | some z =>
          have member : z ∈ s(x, y) := (D.incident z ⟨s(x, y), e⟩).1 hz
          have hpoint := Sym2.mem_iff.1 member
          exact hpoint.imp (congrArg some) (congrArg some)
  have meet {x y u v : Option V} (e : H.Adj x y) (f : H.Adj u v)
      (hne : s(x, y) ≠ s(u, v)) :
      edgeLine x y ∩ edgeLine u v ⊆ pt '' (univ : Set (Option V)) := by
    have againstSpoke (a b z : V) (hab : G.Adj a b) (hz : z ∈ B) :
        innerLine a b ∩ spoke (D.vertexPoint z) ⊆ pt '' (univ : Set (Option V)) := by
      intro p hp
      exact ⟨some z, trivial, (onlyTip hz hp.2 (oldLine hab hp.1)).symm⟩
    have bothSpokes (a b : V) (ha : a ∈ B) (hb : b ∈ B) (distinct : a ≠ b) :
        spoke (D.vertexPoint a) ∩ spoke (D.vertexPoint b) ⊆ pt '' (univ : Set (Option V)) := by
      rw [separate _ (rim a ha) _ (rim b hb) (D.vertexPoint_injective.ne distinct)]
      exact singleton_subset_iff.2 ⟨none, trivial, rfl⟩
    have bothOld {a b x y : V} (ea : G.Adj a b) (ex : G.Adj x y)
        (different : s(some a, some b) ≠ s(some x, some y)) :
        innerLine a b ∩ innerLine x y ⊆ pt '' (univ : Set (Option V)) := by
      intro p hp
      rw [literal ea, literal ex] at hp
      have dis : (D.edge ⟨s(a, b), ea⟩).val ≠ (D.edge ⟨s(x, y), ex⟩).val := by
        intro eq
        apply different
        exact congrArg (Sym2.map some) (congrArg Subtype.val (D.edge.injective (Subtype.ext eq)))
      have hpV := GM11.closure_inter_subset_V (D.edge ⟨s(a, b), ea⟩).2
        (D.edge ⟨s(x, y), ex⟩).2 dis hp
      obtain ⟨w, hw⟩ := D.vertex.surjective ⟨p, hpV⟩
      exact ⟨some w, trivial, congrArg Subtype.val hw⟩
    cases x <;> cases y <;> cases u <;> cases v
    all_goals
      first
      | exact (H.irrefl e).elim
      | exact (H.irrefl f).elim
      | exact againstSpoke _ _ _ e f
      | exact (inter_comm _ _).symm ▸ againstSpoke _ _ _ f e
      | exact bothSpokes _ _ e f (fun eq => hne (by subst_vars; first | rfl | exact Sym2.eq_swap))
      | exact bothOld e f hne
  have linkInfo {t : Sym2 (Option V)} {x y : Option V} (h : J.IsLink t x y) :
      t = s(x, y) ∧ H.Adj x y := ⟨h.1, H.mem_edgeSet.1 (h.1 ▸ h.2)⟩
  obtain ⟨drawing, _, _, _⟩ := GM16.exists_graphDrawing_of_finite_lines
    J (Set.toFinite _) (Set.toFinite _) pt pointInj.injOn L
    (fun t v h => H.irrefl (linkInfo (show J.IsLink t v v from h)).2)
    (fun t _ x y h => (linkInfo h).1.symm ▸ arc (linkInfo h).2)
    (by
      intro t ht z _ hz
      obtain ⟨x, y, h⟩ := J.exists_isLink_of_mem_edgeSet ht
      have infos := linkInfo h
      have pe : pt z ∈ L s(x, y) := infos.1 ▸ hz
      rcases ends infos.2 pe with rfl | rfl
      · exact ⟨y, h⟩
      · exact ⟨x, h.symm⟩)
    (by
      intro t ht q hq hne
      obtain ⟨x, y, h⟩ := J.exists_isLink_of_mem_edgeSet ht
      obtain ⟨u, v, h'⟩ := J.exists_isLink_of_mem_edgeSet hq
      rw [(linkInfo h).1, (linkInfo h').1] at hne ⊢
      exact meet (linkInfo h).2 (linkInfo h').2 hne)
  exact receiver_planar_of_spherical_drawing hS sphere drawing

end Paper2.HighTangle
