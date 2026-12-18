import PaperFour.Lift

namespace PaperFour.CertifiedWheelMinorFourColour
open C21 C21.Graph Finset
open scoped Classical
theorem certified_wheel_minor_four_colour : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (S : Finset (Fin n)), let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val); let planar := fun (V : Type) (J : SimpleGraph V) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) J ∧ ¬ C21.IsMinor K33 J; let cone := SimpleGraph.fromRel (fun x y : Option (Fin n) => (∃ a b : Fin n, x = some a ∧ y = some b ∧ H.Adj a b) ∨ (x = none ∧ ∃ a ∈ S, y = some a)); planar (Option (Fin n)) cone → (∀ (V : Type) [Fintype V] (J : SimpleGraph V), planar V J → ∃ c : V → Fin 4, ∀ x y : V, J.Adj x y → c x ≠ c y) → ∀ (V : Type) [Fintype V] (J : SimpleGraph V), Nonempty (C21.Model J H) → ∃ c : V → Fin 4, ∀ x y : V, J.Adj x y → c x ≠ c y := by
  classical
  intro n H S K33 planar cone hplan hcolour V _ J hJ
  have hadj (a b : Fin n) : cone.Adj (some a) (some b) ↔ H.Adj a b := by
    change ((some a : Option (Fin n)) ≠ some b ∧ (_ ∨ _)) ↔ H.Adj a b
    constructor
    · rintro ⟨_, h | h⟩
      · rcases h with ⟨x, y, hx, hy, e⟩ | ⟨h, _⟩
        · rw [Option.some.inj hx, Option.some.inj hy]
          exact e
        · cases h
      · rcases h with ⟨x, y, hx, hy, e⟩ | ⟨h, _⟩
        · rw [Option.some.inj hx, Option.some.inj hy]
          exact e.symm
        · cases h
    · intro e
      exact ⟨fun h => e.ne (Option.some.inj h), Or.inl (Or.inl ⟨a, b, rfl, rfl, e⟩)⟩
  have he : SimpleGraph.Embedding H cone := by
    refine ⟨⟨some, fun _ _ h => Option.some.inj h⟩, ?_⟩
    intro a b
    exact hadj a b
  have hH : C21.IsMinor H cone := by
    first
    | exact he.isMinor
    | exact C21.IsMinor.ofEmbedding he
    | change Nonempty (C21.Model H cone)
      constructor
      first
      | exact C21.Model.ofEmbedding he
      | apply C21.Model.mk (fun (a : Fin n) (w : Option (Fin n)) => w = some a)
        all_goals
          first
          | intro a
            exact ⟨some a, rfl⟩
          | intro a b e
            exact ⟨some a, rfl, some b, rfl, (hadj a b).2 e⟩
          | intro a b e
            exact ⟨some a, some b, rfl, rfl, (hadj a b).2 e⟩
          | intro a x y hx hy
            change x = some a at hx
            change y = some a at hy
            rw [hx, hy]
            exact .refl rfl
          | intro a x hx y hy
            change x = some a at hx
            change y = some a at hy
            rw [hx, hy]
            exact .refl rfl
          | intro a x y
            have hxy : x = y := Subtype.ext (x.property.trans y.property.symm)
            rw [hxy]
            exact ⟨SimpleGraph.Walk.nil⟩
          | intro a
            constructor
            all_goals
              first
              | exact ⟨⟨some a, rfl⟩⟩
              | intro x y
                have hxy : x = y := Subtype.ext (x.property.trans y.property.symm)
                rw [hxy]
                exact ⟨SimpleGraph.Walk.nil⟩
          | intro a b w ha hb
            exact Option.some.inj (ha.symm.trans hb)
          | intro a b hab
            rw [Set.disjoint_left]
            intro w ha hb
            exact hab (Option.some.inj (ha.symm.trans hb))
          | intros
            simp_all
            done
          | intros
            grind
      | exact?
    | exact?
  have compose {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
      {GA : SimpleGraph A} {GB : SimpleGraph B} {GD : SimpleGraph D}
      (p : C21.IsMinor GA GB) (q : C21.IsMinor GB GD) : C21.IsMinor GA GD := by
    first
    | exact p.trans q
    | exact C21.IsMinor.trans q p
    | exact?
    | change Nonempty (C21.Model GA GB) at p
      change Nonempty (C21.Model GB GD) at q
      change Nonempty (C21.Model GA GD)
      obtain ⟨P⟩ := p
      obtain ⟨Q⟩ := q
      constructor
      first
      | exact P.trans Q
      | exact P.comp Q
      | exact Q.comp P
      | exact?
  have hJcone : C21.IsMinor J cone :=
    compose (show C21.IsMinor J H from hJ) hH
  change (¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) cone) ∧
    (¬ C21.IsMinor K33 cone) at hplan
  apply hcolour V J
  change (¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) J) ∧
    (¬ C21.IsMinor K33 J)
  exact ⟨fun h => hplan.1 (compose h hJcone), fun h => hplan.2 (compose h hJcone)⟩

end PaperFour.CertifiedWheelMinorFourColour

#print axioms PaperFour.CertifiedWheelMinorFourColour.certified_wheel_minor_four_colour
