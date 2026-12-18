import PaperFour

namespace PaperFour.SidePath
open C21 C21.Graph Finset
open scoped Classical
theorem partial_swap_proper (G : Graph) (q : ℕ) (B : Finset (Fin G.n))
    (f g : Fin G.n → Fin q) (i h : Fin q) (C : Fin G.n → Prop)
    (hproper : ∀ a ∉ B, ∀ b ∉ B, G.graph.Adj a b → f a ≠ f b)
    (hCsub : ∀ v, C v → v ∉ B ∧ (f v = i ∨ f v = h))
    (hclosed : ∀ a b, C a → G.graph.Adj a b → b ∉ B → f b = i ∨ f b = h → C b)
    (hmem : ∀ v, C v → g v = Equiv.swap i h (f v))
    (hnot : ∀ v, ¬ C v → g v = f v) :
    ∀ a ∉ B, ∀ b ∉ B, G.graph.Adj a b → g a ≠ g b := by
  intro a ha b hb hab
  by_cases haC : C a <;> by_cases hbC : C b
  · rw [hmem a haC, hmem b hbC]
    intro heq
    exact hproper a ha b hb hab ((Equiv.swap i h).injective heq)
  · rw [hmem a haC, hnot b hbC]
    intro heq
    rcases (hCsub a haC).2 with hfa | hfa
    · rw [hfa, Equiv.swap_apply_left i h] at heq
      exact hbC (hclosed a b haC hab hb (Or.inr heq.symm))
    · rw [hfa, Equiv.swap_apply_right i h] at heq
      exact hbC (hclosed a b haC hab hb (Or.inl heq.symm))
  · rw [hnot a haC, hmem b hbC]
    intro heq
    rcases (hCsub b hbC).2 with hfb | hfb
    · rw [hfb, Equiv.swap_apply_left i h] at heq
      exact haC (hclosed b a hbC hab.symm ha (Or.inr heq))
    · rw [hfb, Equiv.swap_apply_right i h] at heq
      exact haC (hclosed b a hbC hab.symm ha (Or.inl heq))
  · rw [hnot a haC, hnot b hbC]
    exact hproper a ha b hb hab

theorem forced_on_side : ∀ (G : Graph) (q : ℕ) (B T U : Finset (Fin G.n)) (x y z : Fin G.n)
    (f : Fin G.n → Fin q) (s i j h : Fin q),
    (∀ t ∈ T, t ∉ B) → T \ U = {x,y,z} →
    (∀ a ∉ B, ∀ b ∉ B, G.graph.Adj a b → f a ≠ f b) →
    (∀ t ∈ T, f t = s ↔ t ∈ U) →
    f x = i → f y = i → f z = j → i ≠ j → h ≠ i → h ≠ j → h ≠ s →
    (∀ g : Fin G.n → Fin q, (∀ a ∉ B, ∀ b ∉ B, G.graph.Adj a b → g a ≠ g b) →
      (∀ t ∈ T, g t = s ↔ t ∈ U) → ∃ a ∈ T \ U, ∃ b ∈ T \ U, a ≠ b ∧ g a = g b) →
    Within G.graph (fun v => v ∉ B ∧ (f v = i ∨ f v = h)) x y := by
  intro G q B T U x y z f s i j h hTB hTU hproper hU hx hy hz hij hhi hhj hhs hforce
  let P : Fin G.n → Prop := fun v => v ∉ B ∧ (f v = i ∨ f v = h)
  change Within G.graph P x y
  by_contra hconn
  have hxTU : x ∈ T \ U := by
    rw [hTU]
    exact Finset.mem_insert_self x {y, z}
  have hxT : x ∈ T := (Finset.mem_sdiff.mp hxTU).1
  have hxU : x ∉ U := (Finset.mem_sdiff.mp hxTU).2
  have hxis : i ≠ s := by
    intro his
    exact hxU ((hU x hxT).mp (hx.trans his))
  let C : Fin G.n → Prop := fun v => Within G.graph P x v
  have hCsub : ∀ v, C v → v ∉ B ∧ (f v = i ∨ f v = h) := by
    intro v hv
    change P v
    exact Within.finish (G := G.graph) (B := P) (x := x) (y := v)
      (hv : Within G.graph P x v)
  have hclosed : ∀ a b, C a → G.graph.Adj a b → b ∉ B → f b = i ∨ f b = h → C b := by
    intro a b ha hab hb hf
    have hbW : Within G.graph P x b :=
      Within.step (ha : Within G.graph P x a) hab (⟨hb, hf⟩ : P b)
    exact hbW
  have hxC : C x := by
    have hxW : Within G.graph P x x :=
      Within.refl (⟨hTB x hxT, Or.inl hx⟩ : P x)
    exact hxW
  let g : Fin G.n → Fin q := fun v => if C v then Equiv.swap i h (f v) else f v
  have hmem : ∀ v, C v → g v = Equiv.swap i h (f v) := fun v hv => if_pos hv
  have hnot : ∀ v, ¬ C v → g v = f v := fun v hv => if_neg hv
  have hgproper : ∀ a ∉ B, ∀ b ∉ B, G.graph.Adj a b → g a ≠ g b :=
    partial_swap_proper G q B f g i h C hproper hCsub hclosed hmem hnot
  have hgs : ∀ t ∈ T, g t = s ↔ t ∈ U := by
    intro t ht
    by_cases htC : C t
    · have hft_ne : f t ≠ s := by
        rcases (hCsub t htC).2 with hft | hft
        · rw [hft]
          exact hxis
        · rw [hft]
          exact hhs
      have hswap_ne : Equiv.swap i h (f t) ≠ s := by
        rcases (hCsub t htC).2 with hft | hft
        · rw [hft]
          rw [Equiv.swap_apply_left i h]
          exact hhs
        · rw [hft]
          rw [Equiv.swap_apply_right i h]
          exact hxis
      rw [hmem t htC]
      constructor
      · intro hs
        exact absurd hs hswap_ne
      · intro htU
        exact absurd ((hU t ht).mpr htU) hft_ne
    · rw [hnot t htC]
      exact hU t ht
  have hgx : g x = h := by
    rw [hmem x hxC, hx, Equiv.swap_apply_left i h]
  have hgy : g y = i := by
    have hyNot : ¬ C y := hconn
    rw [hnot y hyNot, hy]
  have hgz : g z = j := by
    have hzC : ¬ C z := by
      intro hzIn
      rcases (hCsub z hzIn).2 with hfz | hfz
      · exact hij (hfz.symm.trans hz)
      · exact hhj (hfz.symm.trans hz)
    rw [hnot z hzC, hz]
  obtain ⟨a, haTU, b, hbTU, hab, heq⟩ := hforce g hgproper hgs
  have htri : ∀ t, t ∈ T \ U → t = x ∨ t = y ∨ t = z := by
    intro t ht
    rw [hTU] at ht
    simpa only [Finset.mem_insert, Finset.mem_singleton] using ht
  rcases htri a haTU with ha | ha | ha <;> rcases htri b hbTU with hb | hb | hb
  · exact hab (ha.trans hb.symm)
  · rw [ha, hb] at heq
    exact hhi (hgx.symm.trans (heq.trans hgy))
  · rw [ha, hb] at heq
    exact hhj (hgx.symm.trans (heq.trans hgz))
  · rw [ha, hb] at heq
    exact hhi.symm (hgy.symm.trans (heq.trans hgx))
  · exact hab (ha.trans hb.symm)
  · rw [ha, hb] at heq
    exact hij (hgy.symm.trans (heq.trans hgz))
  · rw [ha, hb] at heq
    exact hhj.symm (hgz.symm.trans (heq.trans hgx))
  · rw [ha, hb] at heq
    exact hij.symm (hgz.symm.trans (heq.trans hgy))
  · exact hab (ha.trans hb.symm)

end PaperFour.SidePath

#print axioms PaperFour.SidePath.forced_on_side
