import PaperFour

namespace PaperFour.Interval
open C21 C21.Graph Finset
open scoped Classical
theorem glue_intervals : ∀ (G : Graph) (R : Finset (Fin G.n)) (b : Fin G.n → Fin 6)
    (fixed : Fin G.n → Prop),
    (∀ x ∉ R, ∀ y ∉ R, G.graph.Adj x y → b x ≠ b y) →
    (∀ a ∈ R, ∃ f : Fin G.n → Fin 6,
      ∀ x, Within G.graph (fun v => v ∈ R) a x →
        (fixed x → f x = b x) ∧
        ∀ y, G.graph.Adj x y → f x ≠ (if y ∈ R then f y else b y)) →
    ∃ d : Fin G.n → Fin 6, (∀ x y, G.graph.Adj x y → d x ≠ d y) ∧
      ∀ x, (x ∉ R ∨ fixed x) → d x = b x := by
  intro G R b fixed hOut hLoc
  have choose_transport :
      ∀ {p q : (Fin G.n → Fin 6) → Prop} (h : p = q)
        (hp : ∃ f, p f) (hq : ∃ f, q f),
        Classical.choose hp = Classical.choose hq := by
    intro p q h hp hq
    subst h
    exact Eq.rec
      (motive := fun hq' (_ : hp = hq') => Classical.choose hp = Classical.choose hq')
      rfl (Subsingleton.elim hp hq)
  have choose_eq : ∀ {a c : Fin G.n} (ha : a ∈ R) (hc : c ∈ R),
      Within G.graph (fun v => v ∈ R) a c →
      Within G.graph (fun v => v ∈ R) c a →
      Classical.choose (hLoc a ha) = Classical.choose (hLoc c hc) := by
    intro a c ha hc hac hca
    let Pa : (Fin G.n → Fin 6) → Prop := fun f =>
      ∀ x, Within G.graph (fun v => v ∈ R) a x →
        (fixed x → f x = b x) ∧
        ∀ y, G.graph.Adj x y → f x ≠ (if y ∈ R then f y else b y)
    let Pc : (Fin G.n → Fin 6) → Prop := fun f =>
      ∀ x, Within G.graph (fun v => v ∈ R) c x →
        (fixed x → f x = b x) ∧
        ∀ y, G.graph.Adj x y → f x ≠ (if y ∈ R then f y else b y)
    have hpred : Pa = Pc := by
      funext f
      refine propext ?_
      constructor
      · intro hf x hx
        exact hf x (Within.trans hac hx)
      · intro hf x hx
        exact hf x (Within.trans hca hx)
    exact choose_transport hpred (hLoc a ha) (hLoc c hc)
  refine ⟨fun x => if hx : x ∈ R then Classical.choose (hLoc x hx) x else b x, ?_, ?_⟩
  · intro x y hxy
    dsimp only
    by_cases hx : x ∈ R
    · by_cases hy : y ∈ R
      · have hxyW : Within G.graph (fun v => v ∈ R) x y :=
          (Within.refl hx).step hxy hy
        have hyxW : Within G.graph (fun v => v ∈ R) y x :=
          (Within.refl hy).step hxy.symm hx
        have hsame := choose_eq hx hy hxyW hyxW
        have hne := (Classical.choose_spec (hLoc x hx) x (Within.refl hx)).2 y hxy
        rw [ite_eq_left hy] at hne
        rw [dite_eq_left hx, dite_eq_left hy]
        rw [hsame] at hne
        rw [hsame]
        exact hne
      · have hne := (Classical.choose_spec (hLoc x hx) x (Within.refl hx)).2 y hxy
        rw [ite_eq_right hy] at hne
        rw [dite_eq_left hx, dite_eq_right hy]
        exact hne
    · by_cases hy : y ∈ R
      · have hne := (Classical.choose_spec (hLoc y hy) y (Within.refl hy)).2 x hxy.symm
        rw [ite_eq_right hx] at hne
        rw [dite_eq_right hx, dite_eq_left hy]
        exact hne.symm
      · rw [dite_eq_right hx, dite_eq_right hy]
        exact hOut x hx y hy hxy
  · intro x hxOr
    rcases hxOr with hx | hfix
    · exact dite_eq_right hx
    · by_cases hr : x ∈ R
      · exact (dite_eq_left hr).trans
          ((Classical.choose_spec (hLoc x hr) x (Within.refl hr)).1 hfix)
      · exact dite_eq_right hr

end PaperFour.Interval
