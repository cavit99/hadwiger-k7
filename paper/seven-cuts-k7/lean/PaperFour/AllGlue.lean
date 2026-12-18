import PaperFour.Interval

namespace PaperFour.AllGlue
open C21 C21.Graph Finset
open scoped Classical
theorem exists_equiv_carry {n : ℕ} (f b : Fin n → Fin 6) (T : Finset (Fin n))
    (h : ∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ b x = b y) :
    ∃ σ : Equiv (Fin 6) (Fin 6), ∀ x ∈ T, σ (f x) = b x := by
  revert h
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨Equiv.refl (Fin 6), fun x hx => by simp at hx⟩
  | insert a s _ ih =>
    intro h
    have hs : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ b x = b y := by
      intro x hx y hy
      exact h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    obtain ⟨σ, hσ⟩ := ih hs
    refine ⟨σ.trans (Equiv.swap (σ (f a)) (b a)), ?_⟩
    intro x hx
    rw [Equiv.trans_apply]
    cases mem_insert.mp hx with
    | inl hxa =>
      rw [hxa]
      exact Equiv.swap_apply_left (σ (f a)) (b a)
    | inr hx =>
      rw [hσ x hx]
      by_cases hcd : σ (f a) = b a
      · rw [hcd, Equiv.swap_self, Equiv.refl_apply]
      · apply Equiv.swap_apply_of_ne_of_ne
        · intro heq
          have hfx : f x = f a := σ.injective (by rw [hσ x hx, heq])
          have hb : b x = b a :=
            (h x (mem_insert_of_mem hx) a (mem_insert_self a s)).mp hfx
          exact hcd (heq.symm.trans hb)
        · intro heq
          have hfx : f x = f a :=
            (h x (mem_insert_of_mem hx) a (mem_insert_self a s)).mpr heq
          exact hcd (by rw [← hfx, hσ x hx, heq])
theorem component_glue : ∀ (G : Graph) (T : Finset (Fin G.n)) (b : Fin G.n → Fin 6),
    (∀ x ∈ T, ∀ y ∈ T, G.graph.Adj x y → b x ≠ b y) →
    (∀ a ∉ T, ∃ f : Fin G.n → Fin 6,
      (∀ x, (x ∈ T ∨ Within G.graph (fun v => v ∉ T) a x) →
       ∀ y, (y ∈ T ∨ Within G.graph (fun v => v ∉ T) a y) →
       G.graph.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ b x = b y)) →
    G.graph.Colorable 6 := by
  intro G T b hT hcomp
  obtain ⟨d, hd, _⟩ :=
    PaperFour.Interval.glue_intervals G Tᶜ b (fun _ => False)
      (by
        intro x hx y hy hxy
        exact hT x (by simpa using hx) y (by simpa using hy) hxy)
      (by
        intro a ha
        obtain ⟨f, hfprop, hfpart⟩ := hcomp a (by simpa using ha)
        obtain ⟨σ, hσ⟩ := exists_equiv_carry f b T hfpart
        refine ⟨fun z => σ (f z), ?_⟩
        intro x hx
        refine ⟨fun hf => False.elim hf, ?_⟩
        intro y hxy
        split
        · rename_i hy
          have hxW : Within G.graph (fun v => v ∉ T) a x :=
            Within.mono (fun v hv => by simpa using hv) hx
          have hyW : Within G.graph (fun v => v ∉ T) a y :=
            Within.step hxW hxy (by simpa using hy)
          intro h
          exact hfprop x (Or.inr hxW) y (Or.inr hyW) hxy (Equiv.injective σ h)
        · rename_i hy
          have hyT : y ∈ T := by simpa using hy
          have hxW : Within G.graph (fun v => v ∉ T) a x :=
            Within.mono (fun v hv => by simpa using hv) hx
          intro h
          rw [← hσ y hyT] at h
          exact hfprop x (Or.inr hxW) y (Or.inl hyT) hxy (Equiv.injective σ h))
  exact ⟨SimpleGraph.Coloring.mk d (fun {x y} hxy => hd x y hxy)⟩

end PaperFour.AllGlue

#print axioms PaperFour.AllGlue.component_glue
