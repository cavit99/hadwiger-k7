module

public import Paper2.HighTangle.RootedPlanting
public import Paper2.HighTangle.SubcubicLift
public import GraphMinor.GM11.Walks

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor SimpleGraph Surface Set

variable {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}

/-- The literal vertices of the original graph whose points survive. -/
abbrev SurfaceGraphDrawing.SurvivingVertices (D : SurfaceGraphDrawing S G) (J : Drawing S) :=
  {v : V // (D.vertex v).val ∈ J.V}

/-- The literal simple graph underlying a subdrawing of a labelled drawing. -/
def SurfaceGraphDrawing.restrictGraph (D : SurfaceGraphDrawing S G) (J : Drawing S) :
    SimpleGraph (D.SurvivingVertices J) where
  Adj u v := ∃ h : G.Adj u.val v.val, (D.edge ⟨s(u.val, v.val), h⟩).val ∈ J.E
  symm := ⟨by
    rintro u v ⟨h, he⟩
    have hsymm : (⟨s(u.val, v.val), h⟩ : G.edgeSet) = ⟨s(v.val, u.val), h.symm⟩ :=
      Subtype.ext Sym2.eq_swap
    exact ⟨h.symm, hsymm ▸ he⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => G.irrefl h⟩

theorem SurfaceGraphDrawing.restrictEdgeProp (D : SurfaceGraphDrawing S G) (J : Drawing S)
    (e : (D.restrictGraph J).edgeSet) :
    ∃ h : Sym2.map Subtype.val e.val ∈ G.edgeSet,
      (D.edge ⟨Sym2.map Subtype.val e.val, h⟩).val ∈ J.E := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ u v => exact he

/-- A geometric subdrawing of a labelled drawing inherits the original labels,
including the edge labels used to recover literal graph walks. -/
noncomputable def SurfaceGraphDrawing.restrictDrawing (D : SurfaceGraphDrawing S G)
    {J : Drawing S} (hsub : J.IsSubdrawing D.drawing) : SurfaceGraphDrawing S (D.restrictGraph J) := by
  classical
  let vMap (x : D.SurvivingVertices J) : J.V := ⟨(D.vertex x.val).val, x.property⟩
  have vInj : Function.Injective vMap := fun a b h =>
    Subtype.ext (D.vertex.injective (Subtype.ext (congrArg (fun x : J.V => x.val) h)))
  have vSurj : Function.Surjective vMap := by
    intro x
    obtain ⟨v, hv⟩ := D.vertex.surjective ⟨x.val, hsub.1 x.property⟩
    have hx : (D.vertex v).val = x.val := congrArg Subtype.val hv
    exact ⟨⟨v, hx.symm ▸ x.property⟩, Subtype.ext hx⟩
  let eOld (e : (D.restrictGraph J).edgeSet) : G.edgeSet :=
    ⟨Sym2.map Subtype.val e.val, (SurfaceGraphDrawing.restrictEdgeProp D J e).choose⟩
  let eMap (e : (D.restrictGraph J).edgeSet) : J.E :=
    ⟨(D.edge (eOld e)).val, (SurfaceGraphDrawing.restrictEdgeProp D J e).choose_spec⟩
  have eInj : Function.Injective eMap := by
    intro e f hef
    have hD : D.edge (eOld e) = D.edge (eOld f) :=
      Subtype.ext (congrArg (fun x : J.E => x.val) hef)
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val (D.edge.injective hD)))
  have eSurj : Function.Surjective eMap := by
    intro e
    obtain ⟨z, hz⟩ := D.edge.surjective ⟨e.val, hsub.2 e.property⟩
    obtain ⟨z, hzG⟩ := z
    induction z using Sym2.inductionOn with
    | _ a b =>
      have heq : (D.edge ⟨s(a, b), hzG⟩).val = e.val := congrArg Subtype.val hz
      have surv (x : V) (hx : x ∈ s(a, b)) : (D.vertex x).val ∈ J.V := by
        have hh : (D.vertex x).val ∈ closure e.val ∩ D.drawing.V :=
          ⟨heq ▸ (D.incident x ⟨s(a, b), hzG⟩).2 hx, (D.vertex x).property⟩
        rw [← Drawing.IsSubdrawing.closure_inter_V hsub e.property] at hh
        exact hh.2
      let u : D.SurvivingVertices J := ⟨a, surv a (Sym2.mem_mk_left _ _)⟩
      let v : D.SurvivingVertices J := ⟨b, surv b (Sym2.mem_mk_right _ _)⟩
      let z' : (D.restrictGraph J).edgeSet := ⟨s(u, v), hzG, heq.symm ▸ e.property⟩
      exact ⟨z', Subtype.ext heq⟩
  refine ⟨J, Equiv.ofBijective vMap ⟨vInj, vSurj⟩, Equiv.ofBijective eMap ⟨eInj, eSurj⟩, ?_⟩
  intro v e
  change (D.vertex v.val).val ∈ closure (D.edge (eOld e)).val ↔ v ∈ e.val
  rw [D.incident]
  change v.val ∈ Sym2.map Subtype.val e.val ↔ v ∈ e.val
  rw [Sym2.mem_map]
  exact ⟨fun ⟨u, hu, he⟩ => (Subtype.ext he : u = v) ▸ hu, fun h => ⟨v, h, rfl⟩⟩

/-- In sufficiently high respectful order, every fixed subcubic sphere
template has a subdivision using surviving vertices and edges of the core. -/
theorem plant_subcubic_in_subdrawing [T2Space S] (dt : DT2014_27) (hS : IsClosedSurface S)
    {U : Type} [Finite U] [LinearOrder U] {L : SimpleGraph U}
    (template : SurfaceGraphDrawing S L) (hdeg : ∀ u, degree L u ≤ 3) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ {W : Type} [Finite W] {Q : SimpleGraph W}
      (core : SurfaceGraphDrawing S Q) {J : Drawing S} (_ : J.IsSubdrawing core.drawing)
      {θ : ℕ} {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
      {dist : Set S → Set S → ℕ}, GM14.HasTangleMetric J θ T dist → d ≤ θ →
      Nonempty (TemplateSubdivision L (core.restrictGraph J)) := by
  obtain ⟨d, hd, hp⟩ := dt hS template
  refine ⟨d, hd, ?_⟩
  intro W _ Q core J hJ θ T dist hMetric hθ
  let emptyRoots (X : Type) : Fin 0 ↪ X := ⟨Fin.elim0, fun x => Fin.elim0 x⟩
  obtain ⟨M, _⟩ := hp (core.restrictDrawing hJ) hMetric hθ (emptyRoots U)
    (emptyRoots (core.SurvivingVertices J)) (fun i => Fin.elim0 i)
  let empty (u : (∅ : Set U)) : core.SurvivingVertices J := False.elim u.property
  obtain ⟨sub, _, _⟩ := subcubic_subdivision_with_leaf_roots M hdeg ∅ empty
    (fun u => False.elim u.property) (fun u => False.elim u.property)
  exact ⟨sub⟩

end Paper2.HighTangle
