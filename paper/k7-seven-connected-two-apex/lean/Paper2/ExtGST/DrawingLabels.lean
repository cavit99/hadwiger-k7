module

public import Paper2.ExtGST.GM22
public import Paper2.ExtGST.SphereDrawing

@[expose] public section

namespace Paper2.ExtGST

open Set Graph GraphMinor Surface GM22

/-- Extend a relabelling of a set to all labels by keeping its
complement in the other summand. -/
noncomputable def extendLabels {α σ : Type} {A : Set α} {S : Set σ} (f : A ≃ S) :
    α ↪ σ ⊕ α := by
  classical
  refine ⟨fun x => if hx : x ∈ A then .inl (f ⟨x, hx⟩).val else .inr x, ?_⟩
  intro x y h
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · simp only [dite_eq_left hx, dite_eq_left hy, Sum.inl.injEq] at h
    exact congrArg Subtype.val (f.injective (Subtype.ext h))
  · simp [hx, hy] at h
  · simp [hx, hy] at h
  · simpa [hx, hy] using h

@[simp]
theorem extendLabels_apply {α σ : Type} {A : Set α} {S : Set σ} (f : A ≃ S)
    {x : α} (hx : x ∈ A) : extendLabels f x = Sum.inl (f ⟨x, hx⟩).val := by
  classical
  change (if h : x ∈ A then Sum.inl (f ⟨x, h⟩).val else Sum.inr x) = _
  exact dite_eq_left hx

@[simp]
theorem extendLabels_apply_of_notMem {α σ : Type} {A : Set α} {S : Set σ} (f : A ≃ S)
    {x : α} (hx : x ∉ A) : extendLabels f x = Sum.inr x := by
  classical
  change (if h : x ∈ A then Sum.inl (f ⟨x, h⟩).val else Sum.inr x) = _
  exact dite_eq_right hx

theorem mapEmbed_extendLabels_eq {α β σ τ : Type} {G : Graph α β} {H : Graph σ τ}
    (f : Iso G H) :
    G.mapEmbed (extendLabels f.vertexEquiv) (extendLabels f.edgeEquiv) =
      H.mapEmbed Function.Embedding.inl Function.Embedding.inl := by
  refine Graph.ext ?_ fun e x y => ?_
  · ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(f.vertexEquiv ⟨a, ha⟩).val, (f.vertexEquiv ⟨a, ha⟩).property,
        (extendLabels_apply f.vertexEquiv ha).symm⟩
    · rintro ⟨a, ha, rfl⟩
      let v := f.vertexEquiv.symm ⟨a, ha⟩
      refine ⟨v.val, v.property, ?_⟩
      rw [extendLabels_apply f.vertexEquiv v.property]
      exact congrArg (Sum.inl ∘ Subtype.val) (f.vertexEquiv.apply_symm_apply ⟨a, ha⟩)
  · constructor
    · rintro ⟨d, a, b, hl, rfl, rfl, rfl⟩
      refine ⟨_, _, _, (f.isLink_iff ⟨d, hl.edge_mem⟩ ⟨a, hl.left_mem⟩ ⟨b, hl.right_mem⟩).1 hl,
        (extendLabels_apply f.edgeEquiv hl.edge_mem).symm,
        (extendLabels_apply f.vertexEquiv hl.left_mem).symm,
        (extendLabels_apply f.vertexEquiv hl.right_mem).symm⟩
    · rintro ⟨d, a, b, hl, rfl, rfl, rfl⟩
      let d' := f.edgeEquiv.symm ⟨d, hl.edge_mem⟩
      let a' := f.vertexEquiv.symm ⟨a, hl.left_mem⟩
      let b' := f.vertexEquiv.symm ⟨b, hl.right_mem⟩
      have hd := f.edgeEquiv.apply_symm_apply ⟨d, hl.edge_mem⟩
      have ha := f.vertexEquiv.apply_symm_apply ⟨a, hl.left_mem⟩
      have hb := f.vertexEquiv.apply_symm_apply ⟨b, hl.right_mem⟩
      refine ⟨d'.val, a'.val, b'.val, (f.isLink_iff d' a' b').2 ?_, ?_, ?_, ?_⟩
      · rw [hd, ha, hb]
        exact hl
      · rw [extendLabels_apply f.edgeEquiv d'.property, hd]
        rfl
      · rw [extendLabels_apply f.vertexEquiv a'.property, ha]
        rfl
      · rw [extendLabels_apply f.vertexEquiv b'.property, hb]
        rfl

/-- The compass is an embedded subgraph after extending its drawing
labels to labels for the whole host graph. -/
theorem mapEmbed_drawing_eq {α β S : Type} [TopologicalSpace S] (G : Graph α β)
    (Γ : GraphDrawing G S) :
    G.mapEmbed (extendLabels Γ.iso.vertexEquiv) (extendLabels Γ.iso.edgeEquiv) =
      Γ.drawing.toEmbeddedGraph Function.Embedding.inl Function.Embedding.inl :=
  mapEmbed_extendLabels_eq Γ.iso

end Paper2.ExtGST
