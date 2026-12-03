module

public import Paper2.RuralNonseparation
public import Paper2.RuralFaceApex

@[expose] public section

namespace Paper2.RuralStrip.OrderedRimPair

open Set SimpleGraph GraphMinor

variable {V : Type} {G : SimpleGraph V} {q n : ℕ} {D : RailDecomp G q (n + 1)}
variable {M : MarkedRimPair D} (R : OrderedRimPair M)

/-- The universal facial fan is planar in the actual embedding. Its
nonalternation theorem gives connectivity after deleting the rim. -/
theorem connected_off_facial_rim [Finite V] (input : BoundedTwExternalInputs) (hom : D.Homogeneous)
    (hJ : IsKConnected 4 (delete G (range M.apices)))
    (E : HP25.PlaneEmbedding G (range M.apices)ᶜ)
    (inside : E.U ⊆ Surface.closedInner (R.facialCurve E)) :
    (G.induce (walkVertices (R.rim 0) ∪ range M.apices)ᶜ).Connected := by
  let A := range M.apices
  let J := delete G A
  let c := R.rim 0
  let C := R.facialCurve E
  have off : ∀ x ∈ c.support, x ∈ Aᶜ :=
    fun _ h => Set.disjoint_left.mp (R.avoids_apices 0) h
  let c' := c.induce Aᶜ off
  have cyc : c'.IsCycle := by
    apply Walk.IsCycle.of_map (f := (Embedding.induce Aᶜ).toHom)
    rw [show c'.map (Embedding.induce Aᶜ).toHom = c from Walk.map_induce c off]
    exact R.isCycle 0
  have mem (x : ↥Aᶜ) : x ∈ walkVertices c' ↔ x.val ∈ walkVertices c := by
    change x ∈ c'.support ↔ x.val ∈ c.support
    rw [Walk.support_induce, List.mem_attachWith]
  let f (x : ↥(univ : Set ↥Aᶜ)) := x.val.val
  have injective : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext he)
  let E₀ := PlaneEmbeddingTransport.onSupport (G := J) E f injective
    (fun x => x.val.property) (fun _ _ e => e)
  have hE : E₀.U ⊆ Surface.closedInner C :=
    (PlaneEmbeddingTransport.onSupport_U_subset E f injective
      (fun x => x.val.property) (fun _ _ e => e)).trans inside
  have jor : Surface.IsOArc C := (R.drawn_rim_cut hom 0 E inside).1
  have on (x : ↥Aᶜ) (hx : x ∈ walkVertices c') : E₀.pt x ∈ C := by
    change PlaneEmbeddingTransport.point E f x ∈ C
    rw [PlaneEmbeddingTransport.point_eq E f x (mem_univ _)]
    exact DrawnPath.pt_mem_lines E c
      (Walk.not_nil_iff_lt_length.mp (R.isCycle 0).not_nil) (fun _ h => off _ h) ((mem x).mp hx)
  obtain ⟨F, inDisc, feet⟩ := ClawDrawing.reparametrise_closed_side E₀ jor hE on
  have planar := ClawDrawing.planar_exterior_fan F inDisc (walkVertices c') feet
  have conn := connected_off_facial_cycle input hJ cyc planar
  let H := (J.induce (walkVertices c')ᶜ)
  let S := (walkVertices c ∪ A)ᶜ
  let project : H →g G.induce S :=
    ⟨fun x => ⟨x.val.val, fun hx => hx.elim
      (fun inC => x.property ((mem x.val).mpr inC)) x.val.property⟩, fun he => he⟩
  refine conn.map project ?_
  intro x
  let y : ↥Aᶜ := ⟨x.val, fun ha => x.property (Or.inr ha)⟩
  have hy : y ∉ walkVertices c' := fun hy => x.property (Or.inl ((mem y).mp hy))
  exact ⟨⟨y, hy⟩, Subtype.ext rfl⟩

end Paper2.RuralStrip.OrderedRimPair
