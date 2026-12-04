module

public import Paper2.ExtGST.GM22
public import Paper2.ExtGST.DrawingLabels

@[expose] public section

namespace Paper2.ExtGST

open Set Graph GraphMinor Surface GM22

variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- Retain the vertices and closed edges of the drawing that miss the
forbidden set. -/
def drawingAvoiding (D : Drawing S) (P : Set S) : Drawing S :=
  D.span (D.V \ P) {e | e ∈ D.E ∧ Disjoint (closure e) P}

@[simp]
theorem drawingAvoiding_V (D : Drawing S) (P : Set S) :
    (drawingAvoiding D P).V = D.V \ P := by
  rw [drawingAvoiding, Drawing.span_V]
  refine subset_antisymm ?_ (fun x hx => Or.inl ⟨hx, hx.1⟩)
  rintro x (⟨hx, _⟩ | hx)
  · exact hx
  · obtain ⟨e, he, hxE, hxV⟩ := mem_iUnion₂.1 hx
    exact ⟨hxV, disjoint_left.1 he.1.2 hxE⟩

@[simp]
theorem drawingAvoiding_E (D : Drawing S) (P : Set S) :
    (drawingAvoiding D P).E = {e | e ∈ D.E ∧ Disjoint (closure e) P} := by
  rw [drawingAvoiding, Drawing.span_E]
  exact inter_eq_left.2 (fun _ he => he.1)

theorem drawingAvoiding_isSubdrawing (D : Drawing S) (P : Set S) :
    (drawingAvoiding D P).IsSubdrawing D := by
  simp only [Drawing.IsSubdrawing, drawingAvoiding_V, drawingAvoiding_E]
  exact ⟨sdiff_subset, fun _ he => he.1⟩

theorem drawingAvoiding_disjoint (D : Drawing S) (P : Set S) :
    Disjoint (drawingAvoiding D P).U P := by
  rw [Drawing.U_eq, drawingAvoiding_V, drawingAvoiding_E]
  refine disjoint_left.2 fun x hx hP => ?_
  rcases hx with h | h
  · exact h.2 hP
  · obtain ⟨e, he, hxE⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 he.2 hxE hP

theorem drawingAvoiding_variant (D : Drawing S) {P T : Set S} (hP : P ⊆ T)
    (hE : ∀ e ∈ D.E, (closure e ∩ P).Nonempty → closure e ⊆ T) :
    IsVariant (drawingAvoiding D P) D T := by
  constructor
  · rw [drawingAvoiding_V]
    exact subset_antisymm (fun _ h => ⟨h.1.1, h.2⟩) (fun _ h => ⟨⟨h.1, fun h' => h.2 (hP h')⟩, h.2⟩)
  · rw [drawingAvoiding_E]
    rintro e ⟨he, hn⟩
    exact (hn he.1).elim
  · rw [drawingAvoiding_E]
    rintro e ⟨he, hn⟩
    apply hE e he
    exact not_disjoint_iff_nonempty_inter.1 (fun hd => hn ⟨he, hd⟩)

omit [T2Space S] in
theorem toEmbeddedGraph_mono {α β : Type} (ιV : S ↪ α) (ιE : Set S ↪ β)
    {D B : Drawing S} (h : B.IsSubdrawing D) :
    B.toEmbeddedGraph ιV ιE ≤ D.toEmbeddedGraph ιV ιE :=
  mapEmbed_mono ιV ιE h.toGraph_le

end Paper2.ExtGST
