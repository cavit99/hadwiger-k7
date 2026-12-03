module

public import Paper2.PlanePartUnion

/-! Transport a plane drawing to a vertex support along an injective graph map. -/

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph Set

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {A : Set V} {R : Set W}

namespace PlaneEmbeddingTransport

open Classical in
noncomputable def point (E : HP25.PlaneEmbedding H R) (f : A → W) (x : V) : ℂ :=
  if h : x ∈ A then E.pt (f ⟨x, h⟩) else 0

open Classical in
noncomputable def line (E : HP25.PlaneEmbedding H R) (f : A → W) (x y : V) : Set ℂ :=
  if hx : x ∈ A then if hy : y ∈ A then E.line (f ⟨x, hx⟩) (f ⟨y, hy⟩) else ∅ else ∅

theorem point_eq (E : HP25.PlaneEmbedding H R) (f : A → W) (x : V) (hx : x ∈ A) :
    point E f x = E.pt (f ⟨x, hx⟩) := dite_eq_left hx

theorem line_eq (E : HP25.PlaneEmbedding H R) (f : A → W)
    (x y : V) (hx : x ∈ A) (hy : y ∈ A) :
    line E f x y = E.line (f ⟨x, hx⟩) (f ⟨y, hy⟩) := by
  unfold line
  rw [dite_eq_left hx, dite_eq_left hy]

/-- Draw the prescribed support by transporting the points and edges of
another drawing. -/
noncomputable def onSupport [Finite V] (E : HP25.PlaneEmbedding H R) (f : A → W) (hf : Function.Injective f)
    (hv : ∀ x, f x ∈ R) (he : ∀ x y : A, G.Adj x.val y.val → H.Adj (f x) (f y)) :
    HP25.PlaneEmbedding G A where
  pt := point E f
  line := line E f
  finite := Set.toFinite _
  injOn := by
    intro x hx y hy h
    rw [point_eq _ _ _ hx, point_eq _ _ _ hy] at h
    exact congrArg Subtype.val (hf (E.injOn (hv ⟨x, hx⟩) (hv ⟨y, hy⟩) h))
  line_comm := by
    intro x y
    classical
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · rw [line_eq _ _ _ _ hx hy, line_eq _ _ _ _ hy hx, E.line_comm]
    · simp [line, hx, hy]
    · simp [line, hx, hy]
    · simp [line, hx, hy]
  isLine := by
    intro x hx y hy h
    rw [point_eq _ _ _ hx, point_eq _ _ _ hy, line_eq _ _ _ _ hx hy]
    exact E.isLine _ (hv ⟨x, hx⟩) _ (hv ⟨y, hy⟩) (he _ _ h)
  inter := by
    intro x hx y hy u hu v huv hxy hedge hne z hz
    rw [line_eq _ _ _ _ hx hy, line_eq _ _ _ _ hu huv] at hz
    have hne' : s(f ⟨x, hx⟩, f ⟨y, hy⟩) ≠ s(f ⟨u, hu⟩, f ⟨v, huv⟩) := by
      intro heq
      change Sym2.map f s(⟨x, hx⟩, ⟨y, hy⟩) = Sym2.map f s(⟨u, hu⟩, ⟨v, huv⟩) at heq
      exact hne (congrArg (Sym2.map Subtype.val) (Sym2.map.injective hf heq))
    obtain ⟨w, ⟨hw, hw'⟩, hpt⟩ :=
      E.inter _ (hv ⟨x, hx⟩) _ (hv ⟨y, hy⟩) _ (hv ⟨u, hu⟩) _ (hv ⟨v, huv⟩)
        (he _ _ hxy) (he _ _ hedge) hne' hz
    have orig (a b : A) (z : A) (h : f z ∈ ({f a, f b} : Set W)) :
        z.val ∈ ({a.val, b.val} : Set V) := by
      rcases h with ha | hb
      · exact Or.inl (congrArg Subtype.val (hf ha))
      · exact Or.inr (congrArg Subtype.val (hf (Set.mem_singleton_iff.mp hb)))
    rcases hw with rfl | hw
    · refine ⟨x, ⟨Or.inl rfl, orig _ _ ⟨x, hx⟩ hw'⟩, ?_⟩
      rw [point_eq _ _ _ hx]
      exact hpt
    · obtain rfl := Set.mem_singleton_iff.mp hw
      refine ⟨y, ⟨Or.inr rfl, orig _ _ ⟨y, hy⟩ hw'⟩, ?_⟩
      rw [point_eq _ _ _ hy]
      exact hpt
  avoid := by
    intro x hx y hy hxy z hz h
    rw [point_eq _ _ _ hz, line_eq _ _ _ _ hx hy] at h
    exact (E.avoid _ (hv ⟨x, hx⟩) _ (hv ⟨y, hy⟩) (he _ _ hxy) _ (hv ⟨z, hz⟩) h).imp
      (fun h => congrArg Subtype.val (hf h)) (fun h => congrArg Subtype.val (hf h))

theorem onSupport_U_subset [Finite V] (E : HP25.PlaneEmbedding H R) (f : A → W)
    (hf : Function.Injective f) (hv : ∀ x, f x ∈ R)
    (he : ∀ x y : A, G.Adj x.val y.val → H.Adj (f x) (f y)) :
    (onSupport E f hf hv he).U ⊆ E.U := by
  intro z hz
  simp only [HP25.PlaneEmbedding.U, Set.mem_union, Set.mem_image, Set.mem_iUnion] at hz ⊢
  rcases hz with ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, ha, hz⟩
  · exact Or.inl ⟨f ⟨x, hx⟩, hv _, (point_eq _ _ _ hx).symm⟩
  · exact Or.inr ⟨f ⟨x, hx⟩, hv _, f ⟨y, hy⟩, hv _, he _ _ ha,
      line_eq _ _ _ _ hx hy ▸ hz⟩

/-- If the transport covers every vertex and edge of the original drawing,
the set of points occupied by the drawing is unchanged. -/
theorem onSupport_U [Finite V] (E : HP25.PlaneEmbedding H R) (f : A → W) (hf : Function.Injective f)
    (hv : ∀ x, f x ∈ R) (he : ∀ x y : A, G.Adj x.val y.val → H.Adj (f x) (f y))
    (cover : ∀ r ∈ R, ∃ x : A, f x = r)
    (edge_cover : ∀ x y : A, H.Adj (f x) (f y) → G.Adj x.val y.val) :
    (onSupport E f hf hv he).U = E.U := by
  ext z
  simp only [HP25.PlaneEmbedding.U, Set.mem_union, Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, ha, hz⟩)
    · exact Or.inl ⟨f ⟨x, hx⟩, hv _, (point_eq _ _ _ hx).symm⟩
    · exact Or.inr ⟨f ⟨x, hx⟩, hv _, f ⟨y, hy⟩, hv _, he _ _ ha,
        line_eq _ _ _ _ hx hy ▸ hz⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, ha, hz⟩)
    · obtain ⟨u, rfl⟩ := cover x hx
      exact Or.inl ⟨u.val, u.property, point_eq _ _ _ u.property⟩
    · obtain ⟨u, rfl⟩ := cover x hx
      obtain ⟨v, rfl⟩ := cover y hy
      refine Or.inr ⟨u.val, u.property, v.val, v.property, edge_cover _ _ ha, ?_⟩
      change z ∈ line E f u.val v.val
      rwa [line_eq _ _ _ _ u.property v.property]

end PlaneEmbeddingTransport
end Paper2
