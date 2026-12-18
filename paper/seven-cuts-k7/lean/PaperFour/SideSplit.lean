import PaperFour.AnyExact
import PaperFour.Orient

namespace PaperFour.SideSplit
open C21 C21.Graph Finset
open scoped Classical
theorem within_side {G : Graph} {A B T : Finset (Fin G.n)} {a x : Fin G.n}
    (hsep : G.Separated A B) (hT : ∀ w : Fin G.n, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (ha : a ∈ B) (p : Within G.graph (fun v => v ∉ T) a x) : x ∈ B := by
  induction p with
  | refl _ => exact ha
  | @step y z _ hadj hv ih =>
    by_cases hA : z ∈ A
    · exact False.elim (hsep.2 z hA y ih hadj.symm)
    · by_cases hB : z ∈ B
      · exact hB
      · exact False.elim (hv ((hT z).2 ⟨hA, hB⟩))
theorem proper_outside_side
    {G : Graph} {q : ℕ} {A B T : Finset (Fin G.n)} {a : Fin G.n}
    {f : Fin G.n → Fin q}
    (hsep : G.Separated A B)
    (hT : ∀ w : Fin G.n, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (ha : a ∈ B)
    (hf : ∀ x : Fin G.n, ¬Within G.graph (fun v => v ∉ T) a x →
      ∀ y : Fin G.n, ¬Within G.graph (fun v => v ∉ T) a y →
        G.graph.Adj x y → f x ≠ f y) :
    ∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → f x ≠ f y := by
  intro x hx y hy hxy
  have hnx : ¬Within G.graph (fun v => v ∉ T) a x := by
    intro p
    exact hx (within_side hsep hT ha p)
  have hny : ¬Within G.graph (fun v => v ∉ T) a y := by
    intro p
    exact hy (within_side hsep hT ha p)
  exact hf x hnx y hny hxy
theorem separated_symm {G : Graph} {A B : Finset (Fin G.n)}
    (h : G.Separated A B) : G.Separated B A := by
  rcases h with ⟨hd, hno⟩
  refine ⟨hd.symm, ?_⟩
  intro a ha b hb hab
  exact hno b hb a ha hab.symm

theorem side_of_cut (G : Graph) (T : Finset (Fin G.n)) (hC : PaperFour.Cut G T) :
    ∃ A B : Finset (Fin G.n),
      A.Nonempty ∧ B.Nonempty ∧ G.Separated A B ∧
        ∀ x : Fin G.n, x ∈ T ↔ x ∉ A ∧ x ∉ B := by
  classical
  rcases hC with ⟨A, hA, hdis, hbd, b, hbA, hbT⟩
  let B := Finset.univ.filter fun x : Fin G.n => x ∉ A ∧ x ∉ T
  refine ⟨A, B, hA, ⟨b, ?_⟩, ?_, ?_⟩
  · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hbA, hbT⟩
  · refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxA hxB
      have hx : x ∉ A ∧ x ∉ T := by
        simpa [B, Finset.mem_filter, Finset.mem_univ, true_and] using hxB
      exact hx.1 hxA
    · intro a ha x hx hax
      have hx' : x ∉ A ∧ x ∉ T := by
        simpa [B, Finset.mem_filter, Finset.mem_univ, true_and] using hx
      have hxbd : x ∈ G.boundary A := by
        rw [mem_vertexBoundary G.graph A x]
        exact ⟨hx'.1, a, ha, hax⟩
      exact hx'.2 (hbd hxbd)
  · intro x
    constructor
    · intro hxT
      refine ⟨Finset.disjoint_right.mp hdis hxT, ?_⟩
      intro hxB
      have hx' : x ∉ A ∧ x ∉ T := by
        simpa [B, Finset.mem_filter, Finset.mem_univ, true_and] using hxB
      exact hx'.2 hxT
    · intro hx
      by_contra hxT
      exact hx.2 (by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hx.1, hxT⟩)

theorem palette_side : ∀ (G : Graph) (q : ℕ) (T U : Finset (Fin G.n)), SevenColour.CriticalAt q G →
    PaperFour.Cut G T → (∀ S ⊂ T, ¬ PaperFour.Cut G S) →
    U ⊆ T → U.Nonempty → G.graph.IsIndepSet (↑U : Set (Fin G.n)) →
    ∃ A B : Finset (Fin G.n), A.Nonempty ∧ B.Nonempty ∧ G.Separated A B ∧
      (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) ∧
      (∃ (f : Fin G.n → Fin q) (i : Fin q),
        (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → f x ≠ f y) ∧ (∀ x ∈ T, f x = i ↔ x ∈ U)) ∧
      (∀ (f : Fin G.n → Fin q) (i : Fin q),
        (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → f x ≠ f y) →
        (∀ x ∈ T, f x = i ↔ x ∈ U) →
        ∃ x ∈ T \ U, ∃ y ∈ T \ U, x ≠ y ∧ f x = f y) := by
  intro G q T U hcrit hCut hmin hUT hUne hInd
  obtain ⟨A0, B0, hA0, hB0, hsep, hpart⟩ := side_of_cut G T hCut
  have hncol : ¬ G.graph.Colorable q := hcrit.1
  obtain ⟨X, hX, hbad⟩ :=
    Orient.choose_obstructed_side G q A0 B0 T U hncol hsep hpart hUT
  rcases hX with hXA | hXB
  · have hs := separated_symm hsep
    have hp : ∀ x : Fin G.n, x ∈ T ↔ x ∉ B0 ∧ x ∉ A0 := by
      intro x
      rw [hpart x]
      exact and_comm
    rcases hA0 with ⟨a, ha⟩
    have haT : a ∉ T := by
      intro h
      exact ((hp a).mp h).2 ha
    obtain ⟨f, i, hf, hexact⟩ :=
      AnyExact.exact_for_palette G q T U hcrit hCut hmin hUT hUne hInd a haT
    refine ⟨B0, A0, hB0, ⟨a, ha⟩, hs, hp, ⟨f, i, proper_outside_side hs hp ha hf, hexact⟩, ?_⟩
    intro f' i' hpf hpe
    exact (hXA ▸ hbad) f' i' hpf hpe
  · rcases hB0 with ⟨a, ha⟩
    have haT : a ∉ T := by
      intro h
      exact ((hpart a).mp h).2 ha
    obtain ⟨f, i, hf, hexact⟩ :=
      AnyExact.exact_for_palette G q T U hcrit hCut hmin hUT hUne hInd a haT
    refine ⟨A0, B0, hA0, ⟨a, ha⟩, hsep, hpart, ⟨f, i, proper_outside_side hsep hpart ha hf, hexact⟩, ?_⟩
    intro f' i' hpf hpe
    exact (hXB ▸ hbad) f' i' hpf hpe

end PaperFour.SideSplit

#print axioms PaperFour.SideSplit.palette_side
