import PaperFour.MonoPrescription
import PaperFour.NoMonochrome

namespace PaperFour.MonoMinor
open C21 C21.Graph Finset
open scoped Classical
lemma exists_injective_colour_map {q : ℕ} (a i j : Fin q) (S : Finset (Fin q))
    (ha : a ∉ S) (hS : S.card + 2 ≤ q) :
    ∃ σ : Equiv.Perm (Fin q), σ a = i ∧ ∀ b ∈ S, σ b ≠ i ∧ σ b ≠ j := by
  classical
  let motive : Finset (Fin q) → Prop := fun T =>
    a ∉ T → T.card + 2 ≤ q →
      ∃ σ : Equiv.Perm (Fin q), σ a = i ∧ ∀ b ∈ T, σ b ≠ i ∧ σ b ≠ j
  refine Finset.induction (motive := motive) ?_ ?_ S ha hS
  · intro _ _
    by_cases hai : a = i
    · refine ⟨Equiv.refl (Fin q), ?_, fun b hb => by simp at hb⟩
      rw [hai]
      exact Equiv.refl_apply i
    · exact ⟨Equiv.swap a i, Equiv.swap_apply_left a i, fun b hb => by simp at hb⟩
  · intro b S hb ih ha hcard
    have haS : a ∉ S := fun h => ha (Finset.mem_insert_of_mem h)
    have hEq : (insert b S).card = S.card + 1 := Finset.card_insert_of_notMem hb
    have hcardS : S.card + 2 ≤ q := by omega
    obtain ⟨σ0, hσa, hσS⟩ := ih haS hcardS
    have hab : a ≠ b := by
      intro hab
      apply ha
      rw [hab]
      exact Finset.mem_insert_self b S
    have hbni : σ0 b ≠ i := fun h => hab (σ0.injective (hσa.trans h.symm))
    by_cases hbj : σ0 b = j
    · have hij : i ≠ j := fun h => hbni (hbj.trans h.symm)
      have himg_j : j ∉ S.image (⇑σ0) := by
        intro hj
        rcases Finset.mem_image.mp hj with ⟨x, hx, hxj⟩
        exact (hσS x hx).2 hxj
      have himg_i : i ∉ S.image (⇑σ0) := by
        intro hi
        rcases Finset.mem_image.mp hi with ⟨x, hx, hxi⟩
        exact (hσS x hx).1 hxi
      have hi_ins : i ∉ insert j (S.image (⇑σ0)) := by
        intro hi
        rcases Finset.mem_insert.mp hi with hieq | hiimg
        · exact hij hieq
        · exact himg_i hiimg
      set F : Finset (Fin q) := insert i (insert j (S.image (⇑σ0))) with hFdef
      have hFcard : F.card = S.card + 2 := by
        rw [hFdef, Finset.card_insert_of_notMem hi_ins, Finset.card_insert_of_notMem himg_j,
          Finset.card_image_of_injective S σ0.injective]
      have hexk : ∃ k : Fin q, k ∉ F := by
        by_contra hk
        have hk' : ∀ k : Fin q, k ∈ F := by
          intro k
          by_contra hkF
          exact hk ⟨k, hkF⟩
        have hsub : (Finset.univ : Finset (Fin q)) ⊆ F := fun x _ => hk' x
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at hle
        omega
      obtain ⟨k, hk⟩ := hexk
      have hki : k ≠ i := by
        intro hki
        apply hk
        rw [hFdef, hki]
        exact Finset.mem_insert_self i _
      have hkj : k ≠ j := by
        intro hkj
        apply hk
        rw [hFdef, hkj]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self j _)
      have hkS : ∀ x ∈ S, σ0 x ≠ k := by
        intro x hx hxeq
        apply hk
        rw [hFdef]
        exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hx, hxeq⟩))
      exact ⟨σ0.trans (Equiv.swap j k),
        by
          rw [Equiv.trans_apply, hσa]
          exact Equiv.swap_apply_of_ne_of_ne hij hki.symm,
        by
          intro x hx
          rcases Finset.mem_insert.mp hx with hxeq | hxmem
          · rw [hxeq]
            rw [Equiv.trans_apply, hbj, Equiv.swap_apply_left]
            exact ⟨hki, hkj⟩
          · have hxij := hσS x hxmem
            rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hxij.2 (hkS x hxmem)]
            exact hxij⟩
    · exact ⟨σ0, hσa, by
        intro x hx
        rcases Finset.mem_insert.mp hx with hxeq | hxmem
        · rw [hxeq]
          exact ⟨hbni, hbj⟩
        · exact hσS x hxmem⟩
theorem mono_minor : ∀ (G : Graph) (q : ℕ) (A B U W C : Finset (Fin G.n)) (f : Fin G.n → Fin q) (s i j : Fin q),
    SevenColour.CriticalAt q G → G.Separated A B → (∀ x, x ∈ U ∪ W ↔ x ∉ A ∧ x ∉ B) →
    (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → f x ≠ f y) → U.card + 2 ≤ q → s ≠ i → s ≠ j → W.card = 3 →
    (∀ x ∈ U, f x = s) → (∀ x ∈ W, f x = i) →
    W ⊆ C → Disjoint C B → Disjoint C U → (G.graph.induce (↑C : Set (Fin G.n))).Connected →
    (∃ x ∈ C, ∃ y ∈ C, x ≠ y) → (∀ x ∉ B, ∀ y ∉ B, Within G.graph (fun z => z ∉ B) x y) →
    ∃ g : Fin G.n → Fin q, (∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → g x ≠ g y) ∧ (∀ x ∈ C, g x = i) ∧
      (∀ x ∈ U, g x ≠ i ∧ g x ≠ j) ∧
      ∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → x ∉ C → y ∉ C → g x = g y := by
  intro G q A B U W C f s i j hcrit _hsep hUW hproper hUcard _hsi _hsj _hW3 hUs hWi hWsub hCB hCU hconn htwo hlink
  have hpre : ∀ x ∉ A, x ∉ B → f x = if x ∈ C then i else s := by
    intro x hxA hxB
    have hxUW : x ∈ U ∪ W := (hUW x).mpr ⟨hxA, hxB⟩
    by_cases hxC : x ∈ C
    · have hxW : x ∈ W := by
        rcases Finset.mem_union.mp hxUW with hxU | hxW
        · exact absurd hxC (Finset.disjoint_right.mp hCU hxU)
        · exact hxW
      rw [if_pos hxC]
      exact hWi x hxW
    · have hxU : x ∈ U := by
        rcases Finset.mem_union.mp hxUW with hxU | hxW
        · exact hxU
        · exact absurd (hWsub hxW) hxC
      rw [if_neg hxC]
      exact hUs x hxU
  obtain ⟨g, hgA, hgC, hgOut, hgCross⟩ :=
    MonoPrescription.mono_prescription G q A B C f s i hcrit hCB hconn htwo hproper hpre
  obtain ⟨c0, hc0, _, _, _⟩ := htwo
  have hCsub : C ⊆ Bᶜ := fun x hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp hCB hx)
  have hUsub : U ⊆ Bᶜ \ C := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨?_, Finset.disjoint_right.mp hCU hx⟩
    exact Finset.mem_compl.mpr ((hUW x).mp (Finset.mem_union.mpr (Or.inl hx))).2
  have hCcol : ∀ x ∈ C, g x = g c0 := fun x hx => hgC x hx c0 hc0
  have hDconn : ∀ x ∈ Bᶜ, ∀ y ∈ Bᶜ, Within G.graph (fun z => z ∈ Bᶜ) x y := by
    intro x hx y hy
    exact C21.Within.mono (fun z hz => Finset.mem_compl.mpr hz)
      (hlink x (Finset.mem_compl.mp hx) y (Finset.mem_compl.mp hy))
  have hsame : ∀ x ∈ Bᶜ \ C, ∀ y ∈ Bᶜ \ C, G.graph.Adj x y → g x = g y := by
    intro x hx y hy hxy
    have hx' := Finset.mem_sdiff.mp hx
    have hy' := Finset.mem_sdiff.mp hy
    exact hgOut x (Finset.mem_compl.mp hx'.1) y (Finset.mem_compl.mp hy'.1) hxy hx'.2 hy'.2
  obtain ⟨e, heC, heU⟩ :=
    NoMonochrome.rename_residual G q Bᶜ C U g (g c0) i j hUsub hUcard hCsub ⟨c0, hc0⟩ hDconn hCcol
      hsame hgCross
  refine ⟨fun x => e (g x), ?_, ?_, ?_, ?_⟩
  · intro x hxA y hyA hxy heq
    exact hgA x hxA y hyA hxy (Equiv.injective e heq)
  · intro x hx
    change e (g x) = i
    exact heC x hx
  · intro x hx
    change e (g x) ≠ i ∧ e (g x) ≠ j
    exact heU x hx
  · intro x hxB y hyB hxy hxC hyC
    change e (g x) = e (g y)
    exact congrArg (fun t => e t) (hgOut x hxB y hyB hxy hxC hyC)

end PaperFour.MonoMinor

#print axioms PaperFour.MonoMinor.mono_minor
