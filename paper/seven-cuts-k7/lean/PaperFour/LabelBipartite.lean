import PaperFour.ShoreLabels
import PaperFour.OrderedHost

namespace PaperFour.LabelBipartite
open C21 C21.Graph Finset
open scoped Classical
private theorem label_bipartite_order (D : Fin 3 → Finset (Fin 4)) :
    ∃ p : Equiv.Perm (Fin 3),
      (D (p 0)).card ≤ (D (p 1)).card ∧
      (D (p 1)).card ≤ (D (p 2)).card ∧
      ((D (p 0)).card = (D (p 1)).card →
        (D (p 1) ∩ D (p 2)).card ≤ (D (p 0) ∩ D (p 2)).card) ∧
      ((D (p 1)).card = (D (p 2)).card →
        (D (p 0) ∩ D (p 2)).card ≤ (D (p 0) ∩ D (p 1)).card) := by
  classical
  let d (i : Fin 3) : ℤ := (D i).card
  let e (i j : Fin 3) : ℤ := (D i ∩ D j).card
  let w (p : Equiv.Perm (Fin 3)) : ℤ :=
    10 * (d (p 1) + 2 * d (p 2)) + e (p 0) (p 1) - e (p 1) (p 2)
  have he0 (i j : Fin 3) : 0 ≤ e i j := by
    dsimp only [e]
    omega
  have he4 (i j : Fin 3) : e i j ≤ 4 := by
    have h := Finset.card_le_card (Finset.subset_univ (D i ∩ D j))
    simp only [Finset.card_univ, Fintype.card_fin] at h
    dsimp only [e]
    omega
  have hecomm (i j : Fin 3) : e i j = e j i := by
    dsimp only [e]
    rw [Finset.inter_comm (D i) (D j)]
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin 3))).Nonempty :=
    ⟨Equiv.refl _, Finset.mem_univ _⟩
  obtain ⟨p, _, hmax⟩ :
      ∃ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))),
        ∀ q ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))), w q ≤ w p := by
    first
    | exact Finset.exists_max_image _ w hne
    | exact?
  let q₁ := (Equiv.swap (0 : Fin 3) 1).trans p
  let q₂ := (Equiv.swap (1 : Fin 3) 2).trans p
  have h₁₀ : q₁ 0 = p 1 := by
    change p (Equiv.swap (0 : Fin 3) 1 0) = p 1
    rw [Equiv.swap_apply_left]
  have h₁₁ : q₁ 1 = p 0 := by
    change p (Equiv.swap (0 : Fin 3) 1 1) = p 0
    rw [Equiv.swap_apply_right]
  have h₁₂ : q₁ 2 = p 2 := by
    change p (Equiv.swap (0 : Fin 3) 1 2) = p 2
    apply congrArg p
    exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h₂₀ : q₂ 0 = p 0 := by
    change p (Equiv.swap (1 : Fin 3) 2 0) = p 0
    apply congrArg p
    exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h₂₁ : q₂ 1 = p 2 := by
    change p (Equiv.swap (1 : Fin 3) 2 1) = p 2
    rw [Equiv.swap_apply_left]
  have h₂₂ : q₂ 2 = p 1 := by
    change p (Equiv.swap (1 : Fin 3) 2 2) = p 1
    rw [Equiv.swap_apply_right]
  have h₁ := hmax q₁ (Finset.mem_univ _)
  have h₂ := hmax q₂ (Finset.mem_univ _)
  dsimp only [w] at h₁ h₂
  rw [h₁₀, h₁₁, h₁₂, hecomm (p 1) (p 0)] at h₁
  rw [h₂₀, h₂₁, h₂₂, hecomm (p 2) (p 1)] at h₂
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · have hlow := he0 (p 1) (p 2)
    have hhigh := he4 (p 0) (p 2)
    have h : d (p 0) ≤ d (p 1) := by omega
    dsimp only [d] at h
    exact_mod_cast h
  · have hlow := he0 (p 0) (p 2)
    have hhigh := he4 (p 0) (p 1)
    have h : d (p 1) ≤ d (p 2) := by omega
    dsimp only [d] at h
    exact_mod_cast h
  · intro h
    have hd : d (p 0) = d (p 1) := by
      dsimp only [d]
      exact_mod_cast h
    have he : e (p 1) (p 2) ≤ e (p 0) (p 2) := by omega
    dsimp only [e] at he
    exact_mod_cast he
  · intro h
    have hd : d (p 1) = d (p 2) := by
      dsimp only [d]
      exact_mod_cast h
    have he : e (p 0) (p 2) ≤ e (p 0) (p 1) := by omega
    dsimp only [e] at he
    exact_mod_cast he

private theorem label_bipartite_hall
    (G : Graph) (R C : Finset (Fin G.n)) (hRC : Disjoint R C)
    (hR : ∀ x ∈ R, ∀ y ∈ R, ¬ G.graph.Adj x y)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ¬ G.graph.Adj x y)
    (hInd : ∀ U ⊆ R ∪ C, (∀ x ∈ U, ∀ y ∈ U, ¬ G.graph.Adj x y) → U.card ≤ 4)
    (r : Fin 3 → Fin G.n) (c : Fin 4 → Fin G.n)
    (hr : Function.Injective r) (hc : Function.Injective c)
    (hrR : ∀ i, r i ∈ R) (hcC : ∀ j, c j ∈ C)
    (D : Fin 3 → Finset (Fin 4))
    (hD : ∀ i j, j ∈ D i ↔ G.graph.Adj (r i) (c j))
    (I : Finset (Fin 3)) (J : Finset (Fin 4))
    (hIJ : ∀ i ∈ I, D i ⊆ J) : I.card ≤ J.card := by
  classical
  let X := I.image r
  let Y := (Finset.univ \ J).image c
  have hXR : X ⊆ R := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    rw [← hi]
    exact hrR i
  have hYC : Y ⊆ C := by
    intro y hy
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
    rw [← hj]
    exact hcC j
  have hXY : Disjoint X Y :=
    Finset.disjoint_left.mpr fun _ hx hy => Finset.disjoint_left.mp hRC (hXR hx) (hYC hy)
  have hsub : X ∪ Y ⊆ R ∪ C := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union.mpr (Or.inl (hXR hx))
    · exact Finset.mem_union.mpr (Or.inr (hYC hx))
  have hcross : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.graph.Adj x y := by
    intro x hx y hy h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_sdiff.mp hj).2 (hIJ i hi ((hD i j).2 h))
  have hb := hInd (X ∪ Y) hsub (by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact hR x (hXR hx) y (hXR hy)
    · exact hcross x hx y hy
    · exact fun h => hcross y hy x hx h.symm
    · exact hC x (hYC hx) y (hYC hy))
  have hcard : (X ∪ Y).card = I.card + (4 - J.card) := by
    rw [Finset.card_union_of_disjoint hXY]
    simp only [X, Y, Finset.card_image_of_injective _ hr,
      Finset.card_image_of_injective _ hc,
      Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ,
      Fintype.card_fin]
  rw [hcard] at hb
  omega

theorem label_bipartite : ∀ (G : Graph) (R C : Finset (Fin G.n)), Disjoint R C → (∀ x ∈ R, ∀ y ∈ R, ¬ G.graph.Adj x y) → (∀ x ∈ C, ∀ y ∈ C, ¬ G.graph.Adj x y) → (∀ U ⊆ R ∪ C, (∀ x ∈ U, ∀ y ∈ U, ¬ G.graph.Adj x y) → U.card ≤ 4) → C.card = 4 → R.card = 3 → ∃ t : Fin 7 → Fin G.n, Function.Injective t ∧ (∀ x, x ∈ R ∪ C ↔ ∃ i, t i = x) ∧ (∀ i j : Fin 4, ¬ G.graph.Adj (t (Fin.castAdd 3 i)) (t (Fin.castAdd 3 j))) ∧ (∀ i j : Fin 3, ¬ G.graph.Adj (t (Fin.natAdd 4 i)) (t (Fin.natAdd 4 j))) ∧ ∃ N : Fin 3 → Finset (Fin 4), (N 0,N 1,N 2) ∈ ([(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({1,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] ++ [(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({1,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] ++ [(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] ++ [(({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))]) ∧ (∀ i : Fin 3, ∀ j : Fin 4, G.graph.Adj (t (Fin.natAdd 4 i)) (t (Fin.castAdd 3 j)) ↔ j ∈ N i) := by
  classical
  intro G R C hRC hR hC hInd hCcard hRcard
  obtain ⟨r₀, hr₀, hrange⟩ := PaperFour.ShoreLabels.shore_labels G.n 3 R hRcard
  obtain ⟨c, hc, hcrange⟩ := PaperFour.ShoreLabels.shore_labels G.n 4 C hCcard
  let D₀ (i : Fin 3) : Finset (Fin 4) :=
    Finset.univ.filter fun j => G.graph.Adj (r₀ i) (c j)
  obtain ⟨s, hs₀₁, hs₁₂, hs₀, hs₁⟩ := label_bipartite_order D₀
  let r (i : Fin 3) := r₀ (s i)
  let D (i : Fin 3) := D₀ (s i)
  have hr : Function.Injective r := hr₀.comp s.injective
  have hrR (i : Fin 3) : r i ∈ R := (hrange _).2 ⟨s i, rfl⟩
  have hcC (j : Fin 4) : c j ∈ C := (hcrange _).2 ⟨j, rfl⟩
  have hD (i : Fin 3) (j : Fin 4) : j ∈ D i ↔ G.graph.Adj (r i) (c j) := by
    simp [D, D₀, r]
  have hHall := label_bipartite_hall G R C hRC hR hC hInd r c hr hc hrR hcC D hD
  have hA : (D 0).Nonempty := by
    apply Finset.card_pos.mp
    have h := hHall {0} (D 0) (by
      intro i hi j hj
      simpa only [Finset.mem_singleton.mp hi] using hj)
    have hcard : 1 ≤ (D 0).card := by
      simpa only [Finset.card_singleton] using h
    exact lt_of_lt_of_le (by decide : 0 < 1) hcard
  have hAB : 2 ≤ (D 0 ∪ D 1).card := by
    have hk : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have h := hHall {0, 1} (D 0 ∪ D 1) (by
      intro i hi j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h
      · rw [h] at hj
        exact Finset.mem_union.mpr (Or.inl hj)
      · rw [h] at hj
        exact Finset.mem_union.mpr (Or.inr hj))
    simpa only [hk] using h
  have hABC : 3 ≤ (D 0 ∪ D 1 ∪ D 2).card := by
    have hk : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
    have h := hHall {0, 1, 2} (D 0 ∪ D 1 ∪ D 2) (by
      intro i hi j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h | h
      · rw [h] at hj
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hj)))
      · rw [h] at hj
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hj)))
      · rw [h] at hj
        exact Finset.mem_union.mpr (Or.inr hj))
    simpa only [hk] using h
  obtain ⟨p, hp⟩ := PaperFour.BipartiteColumns.bipartite_columns
    (D 0) (D 1) (D 2) hA hs₀₁ hs₁₂ hAB hABC hs₀ hs₁
  let c' (j : Fin 4) := c (p.symm j)
  let N (i : Fin 3) := (D i).image p
  let t (i : Fin 7) : Fin G.n :=
    if h : i.val < 4 then
      c' ⟨i.val, h⟩
    else
      r ⟨i.val - 4, by
        have hi := i.isLt
        omega⟩
  have htC (j : Fin 4) : t (Fin.castAdd 3 j) = c' j := by
    have hj : (Fin.castAdd 3 j).val < 4 := j.isLt
    have he : (⟨(Fin.castAdd 3 j).val, hj⟩ : Fin 4) = j := Fin.ext rfl
    simp only [t, dif_pos hj, he]
  have htR (i : Fin 3) : t (Fin.natAdd 4 i) = r i := by
    have hi : ¬ (Fin.natAdd 4 i).val < 4 := by
      change ¬ 4 + i.val < 4
      omega
    simp only [t, dif_neg hi]
    apply congrArg r
    apply Fin.ext
    change 4 + i.val - 4 = i.val
    omega
  have hc' (j : Fin 4) : c' j ∈ C := hcC (p.symm j)
  have hci : Function.Injective c' := hc.comp p.symm.injective
  have hsplit (i : Fin 7) :
      (∃ j : Fin 4, Fin.castAdd 3 j = i) ∨ (∃ j : Fin 3, Fin.natAdd 4 j = i) := by
    by_cases h : i.val < 4
    · exact Or.inl ⟨⟨i.val, h⟩, Fin.ext rfl⟩
    · have hi := i.isLt
      have hj : i.val - 4 < 3 := by omega
      refine Or.inr ⟨⟨i.val - 4, hj⟩, Fin.ext ?_⟩
      change 4 + (i.val - 4) = i.val
      omega
  have hinj : Function.Injective t := by
    intro i j hij
    rcases hsplit i with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases hsplit j with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact congrArg (Fin.castAdd 3) (hci (by simpa only [htC] using hij))
    · have h : c' a = r b := by simpa only [htC, htR] using hij
      have hb : r b ∈ C := h ▸ hc' a
      exact (Finset.disjoint_left.mp hRC (hrR b) hb).elim
    · have h : c' b = r a := by simpa only [htC, htR] using hij.symm
      have ha : r a ∈ C := h ▸ hc' b
      exact (Finset.disjoint_left.mp hRC (hrR a) ha).elim
    · exact congrArg (Fin.natAdd 4) (hr (by simpa only [htR] using hij))
  have htrange (x : Fin G.n) : x ∈ R ∪ C ↔ ∃ i, t i = x := by
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨i, hi⟩ := (hrange x).1 hx
        refine ⟨Fin.natAdd 4 (s.symm i), ?_⟩
        simpa [htR, r] using hi
      · obtain ⟨j, hj⟩ := (hcrange x).1 hx
        refine ⟨Fin.castAdd 3 (p j), ?_⟩
        simpa [htC, c'] using hj
    · rintro ⟨i, hi⟩
      rcases hsplit i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [htC] at hi
        rw [← hi]
        exact Finset.mem_union.mpr (Or.inr (hc' j))
      · rw [htR] at hi
        rw [← hi]
        exact Finset.mem_union.mpr (Or.inl (hrR j))
  refine ⟨t, hinj, htrange, ?_, ?_, N, hp, ?_⟩
  · intro i j
    simpa only [htC] using hC _ (hc' i) _ (hc' j)
  · intro i j
    simpa only [htR] using hR _ (hrR i) _ (hrR j)
  · intro i j
    rw [htR, htC]
    change G.graph.Adj (r i) (c (p.symm j)) ↔ j ∈ (D i).image p
    constructor
    · intro h
      exact Finset.mem_image.mpr ⟨p.symm j, (hD i _).2 h, p.apply_symm_apply j⟩
    · intro h
      obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp h
      have he : k = p.symm j := p.injective (hkj.trans (p.apply_symm_apply j).symm)
      rw [← he]
      exact (hD i k).1 hk

end PaperFour.LabelBipartite

#print axioms PaperFour.LabelBipartite.label_bipartite
