import PaperFour.PaletteSpread
import PaperFour.PaletteEnd
import PaperFour.PaletteFinishReversedSpread

namespace PaperFour.PaletteSimultaneousFromFrame
open C21 C21.Graph Finset
open scoped Classical
theorem palette_simultaneous_from_frame : ∀ (G : Graph) (q : ℕ) (A B U : Finset (Fin G.n)) (x y z : Fin G.n) (a b s : Fin q) (f g : Fin G.n → Fin q) (D : Fin q → Finset (Fin G.n)), let good := fun (S : Finset (Fin G.n)) (c : Fin G.n → Fin q) => ∀ u ∉ S, ∀ v ∉ S, G.graph.Adj u v → c u ≠ c v; let W : Finset (Fin G.n) := {x,y,z}; let I := (Finset.univ : Finset (Fin q)) \ {a,b,s}; SevenColour.CriticalAt q G → G.Separated A B → (∀ v, v ∈ U ∪ W ↔ v ∉ A ∧ v ∉ B) → [a,b,s].Nodup → U.card = I.card + 1 → 3 ≤ I.card → good B f → good A g → (∀ u ∈ U, f u = s) → f x = a → f y = a → f z = b → (∀ h ∈ I, ∀ v ∈ D h, f v = a ∨ f v = b ∨ f v = h) → (∀ h ∈ I, ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ Within G.graph (fun w => w ∉ B ∧ w ∉ D h) u v) → Set.InjOn g (↑U : Set (Fin G.n)) → (∀ u ∈ U, ∀ v ∈ W, g u ≠ g v) → g x = g y → (g x = g z → ∃ J : Finset (Fin G.n), z ∈ J ∧ x ∉ J ∧ y ∉ J ∧ (∀ v ∈ J, v ∉ B ∧ (f v = a ∨ f v = b)) ∧ ∀ v ∈ J, ∀ w ∉ B, G.graph.Adj v w → (f w = a ∨ f w = b) → w ∈ J) → False := by
  classical
  intro G q A B U x y z a b s f g D good W I hcrit hsep hcover hnodup
    hcard hthree hf hg hUs hfx hfy hfz hD hpaths hinjg hgUW hgxy hsupport
  obtain ⟨haTail, htail⟩ := List.nodup_cons.mp hnodup
  have hbTail := (List.nodup_cons.mp htail).1
  have hab : a ≠ b := by
    intro he
    exact haTail (by simp [he])
  have has : a ≠ s := by
    intro he
    exact haTail (by simp [he])
  have hbs : b ≠ s := by
    intro he
    exact hbTail (by simp [he])
  have haI : a ∉ I := by simp [I]
  have hbI : b ∉ I := by simp [I]
  have hsI : s ∉ I := by simp [I]
  have hspare (i : Fin q) (hi : i ∈ I) : i ≠ a ∧ i ≠ b ∧ i ≠ s := by
    have hn : i ∉ ({a, b, s} : Finset (Fin q)) := (Finset.mem_sdiff.mp hi).2
    refine ⟨?_, ?_, ?_⟩ <;> intro he <;> exact hn (by simp [he])
  have hUB : Disjoint U B := by
    apply Finset.disjoint_left.mpr
    intro v hv
    exact ((hcover v).mp (Finset.mem_union.mpr (Or.inl hv))).2
  have hD' (h : Fin q) (hh : h ∈ I) (v : Fin G.n) (hv : v ∈ D h) :
      f v ≠ s ∧ ∀ i ∈ I, i ≠ h → f v ≠ i := by
    rcases hD h hh v hv with ha | hb | he
    · rw [ha]
      exact ⟨has, fun i hi _ => (hspare i hi).1.symm⟩
    · rw [hb]
      exact ⟨hbs, fun i hi _ => (hspare i hi).2.1.symm⟩
    · rw [he]
      exact ⟨(hspare h hh).2.2, fun i _ hih => hih.symm⟩
  by_cases hgxz : g x = g z
  · obtain ⟨J, hzJ, hxJ, hyJ, hJ, hclosed⟩ := hsupport hgxz
    obtain ⟨d, hd, hinjd, himage, hfib, _⟩ :=
      PaletteSpread.spread_classes G q B U f s I D
        hUB hcard hsI hthree hf hUs hD' hpaths
    have hdU (u : Fin G.n) (hu : u ∈ U) : d u ≠ a ∧ d u ≠ b := by
      have hm : d u ∈ insert s I := by
        rw [← himage]
        exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      constructor
      · intro he
        rw [he] at hm
        exact (Finset.mem_insert.mp hm).elim has haI
      · intro he
        rw [he] at hm
        exact (Finset.mem_insert.mp hm).elim hbs hbI
    exact PaletteFinishReversedSpread.palette_finish_reversed_spread
      G q A B U J x y z a b f d g hcrit hsep hcover hab hfx hfy hfz hd hg
      (fun v _ => ⟨hfib a has haI v, hfib b hbs hbI v⟩)
      hinjd hinjg hdU hgUW hgxy hgxz hzJ hxJ hyJ hJ hclosed
  · have hgzx : g z ≠ g x := fun he => hgxz he.symm
    have hfW (v : Fin G.n) (hv : v ∈ W) : f v ≠ s ∧ f v ∉ I := by
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv | hv
      · rw [hv, hfx]
        exact ⟨has, haI⟩
      · rw [hv, hfy]
        exact ⟨has, haI⟩
      · rw [hv, hfz]
        exact ⟨hbs, hbI⟩
    have hmatch (u : Fin G.n) (hu : u ∈ W) (v : Fin G.n) (hv : v ∈ W) :
        f u = f v ↔ g u = g v := by
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;>
        simp [hu, hv, hfx, hfy, hfz, ← hgxy, hab, hab.symm, hgxz, hgzx]
    exact PaletteEnd.spread_contradiction G q A B U W f s I D
      hUB hcard hsI hthree hf hUs hD' hpaths hcrit hsep hcover
      hfW g hg hinjg hgUW hmatch

end PaperFour.PaletteSimultaneousFromFrame

#print axioms PaperFour.PaletteSimultaneousFromFrame.palette_simultaneous_from_frame
