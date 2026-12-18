import PaperFour.TwoBlockRetainedColour

namespace PaperFour.AdjacentFoldRestorationBudgetCriticalSix
open C21 C21.Graph Finset
open scoped Classical
private theorem adjacentFold_star {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) {c : V} {S : Finset V}
    (h : ∀ w ∈ S, H.Adj c w) :
    ∀ a ∈ insert c S, ∀ b ∈ insert c S,
      Within H (fun w => w ∈ insert c S) a b := by
  have hc : c ∈ insert c S := by simp
  have hp : ∀ w ∈ insert c S, Within H (fun x => x ∈ insert c S) c w := by
    intro w hw
    rcases Finset.mem_insert.mp hw with e | hs
    · rw [e]
      exact .refl (e ▸ hc)
    · exact .step (.refl hc) (h w hs) hw
  intro a ha b hb
  exact (hp a ha).reverse.trans (hp b hb)

private theorem adjacentFold_image_erase {V : Type*} [DecidableEq V]
    (S : Finset V) (f : V → Fin 6) {a b : V}
    (hb : b ∈ S) (hab : a ≠ b) (he : f a = f b) :
    S.image f = (S.erase a).image f := by
  ext i
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨w, hw, hi⟩
    by_cases e : w = a
    · subst w
      exact ⟨b, ⟨hab.symm, hb⟩, he.symm.trans hi⟩
    · exact ⟨w, ⟨e, hw⟩, hi⟩
  · rintro ⟨w, ⟨_, hw⟩, hi⟩
    exact ⟨w, hw, hi⟩

private theorem adjacentFold_image_budget {V : Type*} [DecidableEq V]
    (S : Finset V) (f : V → Fin 6) {a b : V}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (he : f a = f b) :
    (S.image f).card + 1 ≤ S.card := by
  rw [adjacentFold_image_erase S f hb hab he]
  have hi : ((S.erase a).image f).card ≤ (S.erase a).card :=
    Finset.card_image_le
  have hs := Finset.card_erase_add_one ha
  omega

private theorem adjacentFold_missing_colour (S : Finset (Fin 6))
    (hS : S.card < 6) : ∃ i : Fin 6, i ∉ S := by
  classical
  by_contra h
  have hU : (Finset.univ : Finset (Fin 6)) ⊆ S := by
    intro i _
    by_contra hi
    exact h ⟨i, hi⟩
  have hi := Finset.card_le_card hU
  simp at hi
  omega

theorem adjacent_fold_restoration_budget_critical_six : ∀ (G : Graph) (z v : Fin G.n) (P Q : Finset (Fin G.n)), SevenColour.CriticalAt 6 G → G.graph.Adj z v → G.deg z ≤ 7 → P.card = 2 → Q.card = 2 → Disjoint P Q → P ⊆ G.neighbours z \ {v} → Q ⊆ G.neighbours z \ {v} → Q ⊆ G.neighbours v \ {z} → G.graph.IsIndepSet (↑P : Set (Fin G.n)) → G.graph.IsIndepSet (↑Q : Set (Fin G.n)) → (G.deg v ≤ 7 ∨ (G.deg v ≤ 8 ∧ P ⊆ G.neighbours v)) → False := by
  classical
  intro G z v P Q hc hzv hdz hPc hQc hPQ hPz hQz hQv hPI hQI hdv
  let A : Finset (Fin G.n) := {z, v}
  let T : Finset (Fin G.n) := Finset.univ \ A
  let X := insert z P
  let Y := insert v Q
  have hT (w : Fin G.n) : w ∈ T ↔ w ≠ z ∧ w ≠ v := by
    simp [T, A, not_or]
  have outside {w : Fin G.n} (hw : w ∈ G.neighbours z \ {v}) :
      w ∈ T := by
    obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hw
    exact (hT w).2 ⟨((G.mem_neighbours z w).1 ha).ne.symm, by simpa using hb⟩
  have hPT : P ⊆ T := fun _ hw => outside (hPz hw)
  have hQT : Q ⊆ T := fun _ hw => outside (hQz hw)
  have inter_eq (c : Fin G.n) (S : Finset (Fin G.n))
      (hcT : c ∉ T) (hST : S ⊆ T) : insert c S ∩ T = S := by
    ext w
    constructor
    · intro hw
      obtain ⟨hi, ht⟩ := Finset.mem_inter.mp hw
      rcases Finset.mem_insert.mp hi with e | hs
      · exact (hcT (e ▸ ht)).elim
      · exact hs
    · intro hw
      exact Finset.mem_inter.mpr ⟨Finset.mem_insert.mpr (Or.inr hw), hST hw⟩
  have hXT : X ∩ T = P := inter_eq z P (fun h => ((hT z).1 h).1 rfl) hPT
  have hYT : Y ∩ T = Q := inter_eq v Q (fun h => ((hT v).1 h).2 rfl) hQT
  have hAD : Disjoint A (∅ ∪ T) := by
    rw [Finset.empty_union]
    exact Finset.disjoint_left.mpr fun _ ha ht => (Finset.mem_sdiff.mp ht).2 ha
  have hcover (w : Fin G.n) : w ∈ A ∪ T := by
    by_cases hw : w ∈ A
    · exact Finset.mem_union.mpr (Or.inl hw)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨by simp, hw⟩))
  have hXY : Disjoint X Y := by
    refine Finset.disjoint_left.mpr ?_
    intro w hx hy
    rcases Finset.mem_insert.mp hx with e | hp
    · rcases Finset.mem_insert.mp hy with e' | hq
      · exact hzv.ne (e.symm.trans e')
      · exact ((hT w).1 (hQT hq)).1 e
    · rcases Finset.mem_insert.mp hy with e | hq
      · exact ((hT w).1 (hPT hp)).2 e
      · exact Finset.disjoint_left.mp hPQ hp hq
  have hXc : 2 ≤ X.card := by
    have hs : P ⊆ X := fun _ hw => Finset.mem_insert.mpr (Or.inr hw)
    simpa only [hPc] using Finset.card_le_card hs
  have hYn : Y.Nonempty := ⟨v, by simp [Y]⟩
  have hblocks : ∀ W ∈ [X, Y],
      (∀ a ∈ W, ∀ b ∈ W, Within G.graph (fun w => w ∈ W) a b) ∧
        G.graph.IsIndepSet (↑(W ∩ T) : Set (Fin G.n)) := by
    intro W hW
    have he : W = X ∨ W = Y := by simpa using hW
    rcases he with e | e
    · rw [e, hXT]
      exact ⟨adjacentFold_star G.graph (fun w hw =>
        (G.mem_neighbours z w).1 (Finset.mem_sdiff.mp (hPz hw)).1), hPI⟩
    · rw [e, hYT]
      exact ⟨adjacentFold_star G.graph (fun w hw =>
        (G.mem_neighbours v w).1 (Finset.mem_sdiff.mp (hQv hw)).1), hQI⟩
  obtain ⟨f, hproper, hret⟩ :=
    TwoBlockRetainedColour.two_block_retained_colour G T A ∅ X Y hc hAD
      (fun w _ => hcover w) (fun w _ => hcover w) hXY hXc hYn hblocks
  rw [Finset.empty_union] at hproper
  obtain ⟨p, p', hpp', hP⟩ := Finset.card_eq_two.mp hPc
  obtain ⟨q, q', hqq', hQ⟩ := Finset.card_eq_two.mp hQc
  have hp : p ∈ P := by simp [hP]
  have hp' : p' ∈ P := by simp [hP]
  have hq : q ∈ Q := by simp [hQ]
  have hq' : q' ∈ Q := by simp [hQ]
  have hfp : f p = f p' :=
    (hret X (by simp) p (by rwa [hXT])).1 p' (by rwa [hXT])
  have hfq : f q = f q' :=
    (hret Y (by simp) q (by rwa [hYT])).1 q' (by rwa [hYT])
  have two_savings (S : Finset (Fin G.n)) (hPS : P ⊆ S) (hQS : Q ⊆ S) :
      (S.image f).card + 2 ≤ S.card := by
    have hqS : q ∈ S.erase p := Finset.mem_erase.mpr
      ⟨fun e => Finset.disjoint_left.mp hPQ (e ▸ hp) hq, hQS hq⟩
    have hqS' : q' ∈ S.erase p := Finset.mem_erase.mpr
      ⟨fun e => Finset.disjoint_left.mp hPQ (e ▸ hp) hq', hQS hq'⟩
    rw [adjacentFold_image_erase S f (hPS hp') hpp' hfp]
    have h₁ := adjacentFold_image_budget (S.erase p) f hqS hqS' hqq' hfq
    have h₂ := Finset.card_erase_add_one (hPS hp)
    omega
  let Sz := (G.neighbours z).erase v
  let Sv := (G.neighbours v).erase z
  have to_erase {a b w : Fin G.n} (hw : w ∈ G.neighbours a \ {b}) :
      w ∈ (G.neighbours a).erase b := by
    obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hw
    exact Finset.mem_erase.mpr ⟨by simpa using hb, ha⟩
  have hSz : Sz.card + 1 = G.deg z :=
    (Finset.card_erase_add_one ((G.mem_neighbours z v).2 hzv)).trans
      (G.card_neighbours z)
  have hSv : Sv.card + 1 = G.deg v :=
    (Finset.card_erase_add_one ((G.mem_neighbours v z).2 hzv.symm)).trans
      (G.card_neighbours v)
  have hQSv : Q ⊆ Sv := fun _ hw => to_erase (hQv hw)
  have hvBudget : (Sv.image f).card < 6 := by
    rcases hdv with hsmall | ⟨hlarge, hPV⟩
    · have h := adjacentFold_image_budget Sv f (hQSv hq) (hQSv hq') hqq' hfq
      omega
    · have hPSv : P ⊆ Sv := by
        intro w hw
        exact Finset.mem_erase.mpr ⟨((hT w).1 (hPT hw)).1, hPV hw⟩
      have h := two_savings Sv hPSv hQSv
      omega
  obtain ⟨cv, hcv⟩ := adjacentFold_missing_colour (Sv.image f) hvBudget
  have hvFresh (w : Fin G.n) (hw : w ≠ z) (hvw : G.graph.Adj v w) :
      cv ≠ f w := by
    intro e
    exact hcv (Finset.mem_image.mpr
      ⟨w, Finset.mem_erase.mpr ⟨hw, (G.mem_neighbours v w).2 hvw⟩, e.symm⟩)
  let g (w : Fin G.n) := if w = v then cv else f w
  have hg (a b : Fin G.n) (ha : a ≠ z) (hb : b ≠ z) (hab : G.graph.Adj a b) :
      g a ≠ g b := by
    by_cases h : a = v
    · subst a
      simpa [g, hab.ne.symm] using hvFresh b hb hab
    · by_cases e : b = v
      · subst b
        simpa [g, h] using (hvFresh a ha hab.symm).symm
      · simpa [g, h, e] using hproper a ((hT a).2 ⟨ha, h⟩)
          b ((hT b).2 ⟨hb, e⟩) hab
  have hzBudget : (insert cv (Sz.image f)).card < 6 := by
    have h := two_savings Sz (fun _ hw => to_erase (hPz hw))
      (fun _ hw => to_erase (hQz hw))
    have hi : (insert cv (Sz.image f)).card ≤ (Sz.image f).card + 1 := by
      first
      | exact Finset.card_insert_le _ _
      | exact Finset.card_insert_le
    omega
  obtain ⟨cz, hcz⟩ := adjacentFold_missing_colour _ hzBudget
  have hzFresh (w : Fin G.n) (hzw : G.graph.Adj z w) : cz ≠ g w := by
    intro e
    apply hcz
    by_cases hw : w = v
    · exact Finset.mem_insert.mpr (Or.inl (by simpa [g, hw] using e))
    · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨w, ?_, ?_⟩))
      · exact Finset.mem_erase.mpr ⟨hw, (G.mem_neighbours z w).2 hzw⟩
      · simpa [g, hw] using e.symm
  let F (w : Fin G.n) := if w = z then cz else g w
  have hF (a b : Fin G.n) (hab : G.graph.Adj a b) : F a ≠ F b := by
    by_cases h : a = z
    · subst a
      simpa [F, hab.ne.symm] using hzFresh b hab
    · by_cases e : b = z
      · subst b
        simpa [F, h] using (hzFresh a hab.symm).symm
      · simpa [F, h, e] using hg a b h e hab
  have hcolour : G.graph.Colorable 6 := by
    exact ⟨⟨F, by intro a b hab; exact hF a b hab⟩⟩
  have hcG := (SevenColour.six_critical G).1 hc
  have hcP := (G.critical_iff_paper2).1 hcG
  first
  | exact hcP.1 hcolour
  | exact hc.1 hcolour
  | exact hcG.1 hcolour
  | exact hcP.1 ⟨F, hF⟩
  | exact hc.1 ⟨F, hF⟩
  | exact hcG.1 ⟨F, hF⟩
  | exact hcP.1 ⟨F, by intro a b hab; exact hF a b hab⟩
  | exact hc.1 ⟨F, by intro a b hab; exact hF a b hab⟩
  | exact hcG.1 ⟨F, by intro a b hab; exact hF a b hab⟩
  | exact (show ¬ G.graph.Colorable 6 from by
      unfold Paper2.MinorMinimalNonSixColourable at hcP
      solve_by_elim) hcolour

end PaperFour.AdjacentFoldRestorationBudgetCriticalSix

#print axioms PaperFour.AdjacentFoldRestorationBudgetCriticalSix.adjacent_fold_restoration_budget_critical_six
