import PaperFour.ReachBlock

namespace PaperFour.SpareBlocks
open C21 C21.Graph Finset
open scoped Classical
theorem within_inComponent {V : Type u} {G : SimpleGraph V} {B : V → Prop} {x y : V}
    (p : Within G B x y) : Within G (fun v => Within G B x v) x y := by
  induction p with
  | refl h => exact Within.refl (Within.refl h)
  | step q e hz ih => exact Within.step ih e (Within.step q e hz)

theorem spare_blocks : ∀ (G : Graph) (q : ℕ) (B : Finset (Fin G.n)) (x y z : Fin G.n) (f : Fin G.n → Fin q) (i j h : Fin q),
    x ∉ B → z ∉ B → f x = i → f z = j → j ≠ i → j ≠ h →
    Within G.graph (fun v => v ∉ B ∧ (f v = i ∨ f v = h)) x y →
    ∃ C R : Finset (Fin G.n), x ∈ C ∧ y ∈ C ∧ z ∈ R ∧ Disjoint C R ∧ Disjoint C B ∧ Disjoint R B ∧
      (G.graph.induce (↑C : Set (Fin G.n))).Connected ∧
      (∀ a ∈ R, Within G.graph (fun v => v ∈ R) z a) ∧
      (∀ a ∈ C, f a = i ∨ f a = h) ∧ (∀ a ∈ R, f a = j ∨ f a = h) ∧
      (∀ a ∈ C, ∀ b ∉ B, G.graph.Adj a b → (f b = i ∨ f b = h) → b ∈ C) ∧
      ∀ a ∈ R, ∀ b ∉ B, b ∉ C → G.graph.Adj a b → (f b = j ∨ f b = h) → b ∈ R := by
  intro G q B x y z f i j h hxB hzB hfx hfz hji hjh hxy
  have hPx : x ∉ B ∧ (f x = i ∨ f x = h) := ⟨hxB, Or.inl hfx⟩
  obtain ⟨C, hxC, hCiff, hCP, hCconn, hCclosed⟩ :=
    ReachBlock.reach_block G (fun v => v ∉ B ∧ (f v = i ∨ f v = h)) x hPx
  have hyC : y ∈ C := (hCiff y).2 hxy
  have hzC : z ∉ C := by
    intro hzmem
    rcases (hCP z hzmem).2 with hzi | hzh
    · exact hji (hfz.symm.trans hzi)
    · exact hjh (hfz.symm.trans hzh)
  have hQz : z ∉ B ∧ z ∉ C ∧ (f z = j ∨ f z = h) := ⟨hzB, hzC, Or.inl hfz⟩
  obtain ⟨R, hzR, hRiff, hRQ, _, hRclosed⟩ :=
    ReachBlock.reach_block G (fun v => v ∉ B ∧ v ∉ C ∧ (f v = j ∨ f v = h)) z hQz
  refine ⟨C, R, hxC, hyC, hzR, ?_, ?_, ?_, hCconn, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a haC haR
    exact (hRQ a haR).2.1 haC
  · rw [Finset.disjoint_left]
    intro a haC haB
    exact (hCP a haC).1 haB
  · rw [Finset.disjoint_left]
    intro a haR haB
    exact (hRQ a haR).1 haB
  · intro a ha
    exact Within.mono (fun v hv => (hRiff v).2 hv) (within_inComponent ((hRiff a).1 ha))
  · intro a ha
    exact (hCP a ha).2
  · intro a ha
    exact (hRQ a ha).2.2
  · intro a ha b hbB hadj hcol
    exact hCclosed a ha b hadj ⟨hbB, hcol⟩
  · intro a ha b hbB hbC hadj hcol
    exact hRclosed a ha b hadj ⟨hbB, hbC, hcol⟩

end PaperFour.SpareBlocks

#print axioms PaperFour.SpareBlocks.spare_blocks
