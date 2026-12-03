module

public import Paper2.ExtremeStripData
public import Paper2.StripFanDrawing
public import Paper2.CapDiskPlacement

@[expose] public section

namespace Paper2.RailDecomp

open Set GraphMinor SimpleGraph

variable {V : Type} {G : SimpleGraph V} {q n t : ℕ} {D : RailDecomp G q (n + 1)}
variable {a b : Fin (n + 1)} {hab : a ≤ b}

/-- The disc strip includes the surviving stationary attachments. The
exterior shares exactly those attachments and the two end portals. -/
def stripSupport (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)}
    (hab : a ≤ b) (ρ : Fin t → Fin q) (A : Set V) : Set ↥Aᶜ :=
  Subtype.val ⁻¹' (D.advancingSectionVertices hab ρ ∪ (D.advancingSectionStationary hab ρ \ A))

theorem strip_inter_exterior [Finite V] (ρ : Fin t ↪ Fin q) (A : Set V)
    (moving : ∀ i, ¬ D.Stationary (ρ i)) (advances : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (hA : A ⊆ D.stationaryVertices) (x : D.stripOutside hab ρ A) :
    x.val ∈ D.stripSupport hab ρ A ↔ x ∈ range (D.stripSociety hab ρ A moving advances hA).boundary := by
  rw [D.stripSociety_boundary ρ A moving advances hA]
  constructor
  · rintro (h | h)
    · exact Or.inl (by_contra (fun hn => x.property ⟨h, hn⟩))
    · exact Or.inr h
  · rintro (⟨i, hi⟩ | hi)
    · exact Or.inl (hi ▸ D.stripEnd_mem (hab := hab) ρ i)
    · exact Or.inr hi

/-- Glue the strip to a rural exterior at their actual common boundary.
The resulting drawing keeps every point coordinate of the strip. -/
theorem strip_glue_rural [Finite V] (ρ : Fin t ↪ Fin q) (ht : 2 ≤ t) (A : Set V)
    (moving : ∀ i, ¬ D.Stationary (ρ i)) (advances : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (hA : A ⊆ D.stationaryVertices)
    (closed : ∀ i r, D.BridgeAdjacent hab (ρ i) r → r ∈ range ρ ∨ D.Stationary r)
    (rural : (D.stripSociety hab ρ A moving advances hA).Rural)
    (E : HP25.PlaneEmbedding (delete G A) (D.stripSupport hab ρ A))
    (inside : E.U ⊆ {z : ℂ | ‖z‖ ≤ 1})
    (order : ClockwiseCircleOrder 1
      (fun i => E.pt ((D.stripSociety hab ρ A moving advances hA).boundary i).val)) :
    ∃ F : HP25.PlaneEmbedding (delete G A) univ,
      ∀ x ∈ D.stripSupport hab ρ A, F.pt x = E.pt x := by
  classical
  let J := delete G A
  let core := D.stripSupport hab ρ A
  let out := D.stripOutside hab ρ A
  let S := D.stripSociety hab ρ A moving advances hA
  let p := fun i => E.pt (S.boundary i).val
  obtain ⟨F, pos, hF, cuff⟩ := CapDiscCleanup.place S rural true (q := p) (r := 1)
    (by have := ht; omega) zero_lt_one order
  let inner : J.Subgraph := (⊤ : J.Subgraph).induce core
  let outer : J.Subgraph := (⊤ : J.Subgraph).induce out
  let part (i : Bool) : J.Subgraph := if i then outer else inner
  let dIn : HP25.PlaneEmbedding inner.spanningCoe inner.verts :=
    PlaneEmbeddingTransport.onSupport E Subtype.val Subtype.val_injective
      (fun x => x.property) (fun _ _ he => he.2.2)
  let dOut : HP25.PlaneEmbedding outer.spanningCoe outer.verts :=
    PlaneEmbeddingTransport.onSupport F (fun x => x) (fun _ _ he => he)
      (fun _ => mem_univ _) (fun _ _ he => he.2.2)
  have dInU : dIn.U = E.U := PlaneEmbeddingTransport.onSupport_U _ _ _ _ _
    (fun x hx => ⟨⟨x, hx⟩, rfl⟩) (fun x y he => ⟨x.property, y.property, he⟩)
  have dOutU : dOut.U = F.U := PlaneEmbeddingTransport.onSupport_U _ _ _ _ _
    (fun x _ => ⟨x, rfl⟩) (fun x y he => ⟨x.property, y.property, he⟩)
  let drawing : ∀ i, HP25.PlaneEmbedding (part i).spanningCoe (part i).verts
    | false => dIn
    | true => dOut
  have pointIn (x : ↥Aᶜ) (hx : x ∈ core) : dIn.pt x = E.pt x :=
    PlaneEmbeddingTransport.point_eq _ _ _ hx
  have pointOut (x : ↥Aᶜ) (hx : x ∈ out) : dOut.pt x = F.pt ⟨x, hx⟩ :=
    PlaneEmbeddingTransport.point_eq F (fun (z : outer.verts) => z) x hx
  have agree (x : ↥Aᶜ) (hc : x ∈ core) (ho : x ∈ out) : dIn.pt x = dOut.pt x := by
    obtain ⟨i, hi⟩ := (D.strip_inter_exterior ρ A moving advances hA ⟨x, ho⟩).mp hc
    calc
      dIn.pt x = E.pt x := pointIn x hc
      _ = p i := (congrArg (fun y : out => E.pt y.val) hi).symm
      _ = F.pt (S.boundary i) := (congrFun pos i).symm
      _ = dOut.pt x := (congrArg F.pt hi).trans (pointOut x ho).symm
  have meet (z : ℂ) (hi : z ∈ dIn.U) (ho : z ∈ dOut.U) :
      ∃ x, x ∈ core ∧ x ∈ out ∧ dIn.pt x = z ∧ dOut.pt x = z := by
    rw [dInU] at hi
    rw [dOutU] at ho
    have hnorm : ‖z‖ = 1 := le_antisymm (inside hi) (hF ho)
    obtain ⟨i, rfl⟩ := (show z ∈ range p from cuff ▸ And.intro ho hnorm)
    have hc := (D.strip_inter_exterior ρ A moving advances hA (S.boundary i)).mpr (mem_range_self i)
    refine ⟨(S.boundary i).val, hc, (S.boundary i).property,
      pointIn _ hc, ?_⟩
    exact (pointOut _ (S.boundary i).property).trans (congrFun pos i)
  let U : PlanePartUnion part := {
    drawing := drawing
    agreed := by
      intro i j x hi hj
      cases i <;> cases j
      · rfl
      · exact agree x hi hj
      · exact (agree x hj hi).symm
      · rfl
    shared := by
      intro i j hne z hz h'
      cases i <;> cases j
      · exact (hne rfl).elim
      · exact meet z hz h'
      · obtain ⟨x, hi, ho, ei, eo⟩ := meet z h' hz
        exact ⟨x, ho, hi, eo, ei⟩
      · exact (hne rfl).elim }
  have coverV (x : ↥Aᶜ) : x ∈ core ∨ x ∈ out := by
    by_cases h : x ∈ out
    · exact Or.inr h
    · exact Or.inl (Or.inl (Classical.byContradiction fun hc => h (fun hm => hc hm.1)))
  have coreEdge {u v : ↥Aᶜ} (hu : u ∉ out) (e : J.Adj u v) :
      inner.Adj u v := by
    have hu' : u.val ∈ D.advancingSectionVertices hab ρ \ range (D.stripEnd a b ρ) :=
      Classical.not_not.1 hu
    have hp : u.val ∉ (D.asSectionRailBoundary hab ρ ρ.injective advances).portals := by
      rw [← D.stripEnd_range ρ ρ.injective advances]
      exact hu'.2
    have hv := D.advancingSection_closed hab ρ ρ.injective advances closed hu'.1 hp e
    exact ⟨Or.inl hu'.1, hv.imp_right (fun h => ⟨h, v.property⟩), e⟩
  have top : (⨆ i, part i) = ⊤ := by
    apply top_unique
    refine ⟨?_, ?_⟩
    · intro x _
      rw [Subgraph.verts_iSup, mem_iUnion]
      exact (coverV x).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
    · intro u v e
      apply Subgraph.iSup_adj.mpr
      by_cases hu : u ∈ out
      · by_cases hv : v ∈ out
        · exact ⟨true, hu, hv, e⟩
        · exact ⟨false, inner.adj_symm (coreEdge hv e.symm)⟩
      · exact ⟨false, coreEdge hu e⟩
  let emb_type : HP25.PlaneEmbedding (⨆ i, part i).spanningCoe (⨆ i, part i).verts :=
    U.embedding
  let H : HP25.PlaneEmbedding (⊤ : J.Subgraph).spanningCoe (⊤ : J.Subgraph).verts := top ▸ emb_type
  refine ⟨H, fun x hx => ?_⟩
  have h := U.embedding_pt_eq (i := false) (x := x) hx
  change emb_type.pt x = dIn.pt x at h
  have projection : ∀ {P Q : J.Subgraph} (e : P = Q)
      (B : HP25.PlaneEmbedding P.spanningCoe P.verts) (x : ↥Aᶜ),
      (e ▸ B : HP25.PlaneEmbedding Q.spanningCoe Q.verts).pt x = B.pt x := by
    intro P Q e B x
    subst Q
    rfl
  exact (show H.pt x = emb_type.pt x from projection top emb_type x).trans
    (h.trans (pointIn x hx))

end Paper2.RailDecomp
