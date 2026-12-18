import PaperFour.HFive
import PaperFour.CriticalSixTriangleRemainderBlocksOppositeLinks
import PaperFour.CriticalSixRimPairBlockedByTwoReservedColours

namespace PaperFour.CriticalSixHfiveCloseFromAlignedPastedRim
open C21 C21.Graph Finset
open scoped Classical
theorem critical_six_hfive_close_from_aligned_pasted_rim : ∀ (G : Graph) (T A B : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), SevenColour.CriticalAt 6 G → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → G.boundary A = T → G.boundary B = T → Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → let E := ([(1,2),(1,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); (∀ i j, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → let linked := fun (U : Finset (Fin G.n)) (a b c d : Fin 7) => ∃ X Y : Finset (Fin G.n), X ⊆ U ∪ T ∧ Y ⊆ U ∪ T ∧ Disjoint X Y ∧ X ∩ T = {t a,t b} ∧ Y ∩ T = {t c,t d} ∧ (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y); (∀ U ∈ [A,B], ∀ a b c d e f g h : Fin 7, [a,b,c,d].Nodup → [e,f,g,h].Nodup → ¬ linked U a b c d → ¬ linked U e f g h → 3 ≤ (({a,b,c,d} : Finset (Fin 7)) ∩ {e,f,g,h}).card) → (∀ U ∈ [A,B], (({0,3,4,5} : Finset (Fin 7)).filter (fun x => ¬ linked U 1 2 x 6)).card ≤ 2 ∧ (({0,1,4,5} : Finset (Fin 7)).filter (fun x => ¬ linked U 3 6 2 x)).card ≤ 2) → (∀ U ∈ [A,B], ∀ i : Fin 7, (i = 4 ∨ i = 5) → ¬ linked U 1 2 i 6 → ¬ linked U 3 6 2 i → let r := fun j : Fin 4 => t (([1,i,3,6] : List (Fin 7)).getD j.val 0); ∃ H : SimpleGraph (Fin G.n), (∀ j, H.Adj (r j) (r (j + 1))) ∧ (∀ x ∈ U, ∀ y ∈ U, G.graph.Adj x y → H.Adj x y) ∧ (∀ x ∈ U, ∀ j, G.graph.Adj x (r j) → H.Adj x (r j)) ∧ (∀ (I : Finset (Fin 4)) (J : SimpleGraph (Sum (↥U) (↥I))), Nonempty (C21.Model J H) → ∃ k : Sum (↥U) (↥I) → Fin 4, ∀ x y, J.Adj x y → k x ≠ k y)) → False := by
  intro G T A B t hcrit hsep hcomp hAT hBT hinj ht hind E hE linked hover hcap hpaste
  have hTi (i : Fin 7) : t i ∈ T := (ht _).2 ⟨i, rfl⟩
  have hTimage : T = (Finset.univ : Finset (Fin 7)).image t := by
    ext x
    simp only [ht x, Finset.mem_image, Finset.mem_univ, true_and]
  have hmem (S : Finset (Fin 7)) (i : Fin 7) : t i ∈ S.image t ↔ i ∈ S := by
    constructor
    · intro h
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
      rw [← hinj he]
      exact hj
    · intro hi
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hdisj (S R : Finset (Fin 7)) (h : Disjoint S R) :
      Disjoint (S.image t) (R.image t) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.disjoint_left.mp h hi ((hmem R i).mp hy)
  have hdiff (S : Finset (Fin 7)) :
      T \ S.image t = (Finset.univ \ S).image t := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, rfl⟩ := (ht x).mp (Finset.mem_sdiff.mp hx).1
      exact (hmem _ _).mpr (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun hi => (Finset.mem_sdiff.mp hx).2 ((hmem _ _).mpr hi)⟩)
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_sdiff.mpr
        ⟨hTi i, fun h => (Finset.mem_sdiff.mp hi).2 ((hmem _ _).mp h)⟩
  have hadj (i j : Fin 7) (hlt : i < j) (hn : (i,j) ∉ E) : G.graph.Adj (t i) (t j) := by
    by_contra h
    exact hn ((hE i j).mpr ⟨hlt, h⟩)
  have hpair (i j : Fin 7) (hn : ¬ G.graph.Adj (t i) (t j)) :
      G.graph.IsIndepSet (↑({t i,t j} : Finset (Fin G.n)) : Set (Fin G.n)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hn
    · exact fun h => hn h.symm
    · exact (hxy rfl).elim
  have hopp (a b c d p q s : Fin 7)
      (hab : (a,b) ∈ E) (hcd : (c,d) ∈ E)
      (hall : ({a,b} : Finset (Fin 7)) ∪ {c,d} ∪ {p,q,s} = Finset.univ)
      (hPQ : Disjoint ({a,b} : Finset (Fin 7)) {c,d})
      (hPD : Disjoint ({a,b} : Finset (Fin 7)) {p,q,s})
      (hQD : Disjoint ({c,d} : Finset (Fin 7)) {p,q,s})
      (hD : ({p,q,s} : Finset (Fin 7)).card = 3)
      (hcl : ∀ x y : Fin 7, x ∈ ({p,q,s} : Finset (Fin 7)) →
        y ∈ ({p,q,s} : Finset (Fin 7)) → x ≠ y → (x,y) ∉ E) :
      ¬ (linked A a b c d ∧ linked B a b c d) := by
    let P : Finset (Fin G.n) := {t a,t b}
    let Q : Finset (Fin G.n) := {t c,t d}
    let D : Finset (Fin G.n) := {t p,t q,t s}
    have hPim : ({a,b} : Finset (Fin 7)).image t = P := by simp [P]
    have hQim : ({c,d} : Finset (Fin 7)).image t = Q := by simp [Q]
    have hDim : ({p,q,s} : Finset (Fin 7)).image t = D := by simp [D]
    have hpart : T = P ∪ Q ∪ D := by
      rw [hTimage, ← hPim, ← hQim, ← hDim, ← Finset.image_union, ← Finset.image_union, hall]
    have hpq : Disjoint P Q := hPim ▸ hQim ▸ hdisj _ _ hPQ
    have hpd : Disjoint P D := hPim ▸ hDim ▸ hdisj _ _ hPD
    have hqd : Disjoint Q D := hQim ▸ hDim ▸ hdisj _ _ hQD
    have hp : P.card = 2 := Finset.card_eq_two.mpr
      ⟨t a, t b, fun h => (ne_of_lt ((hE a b).mp hab).1) (hinj h), rfl⟩
    have hq : Q.card = 2 := Finset.card_eq_two.mpr
      ⟨t c, t d, fun h => (ne_of_lt ((hE c d).mp hcd).1) (hinj h), rfl⟩
    have hd : D.card = 3 := by
      rw [← hDim, Finset.card_image_of_injective _ hinj, hD]
    have htriangle : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → G.graph.Adj x y := by
      intro x hx y hy hne
      rw [← hDim] at hx hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hij : i ≠ j := fun h => hne (congrArg t h)
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact hadj i j hlt (hcl i j hi hj hij)
      · exact (hadj j i hlt (hcl j i hj hi hij.symm)).symm
    exact CriticalSixTriangleRemainderBlocksOppositeLinks.critical_six_triangle_remainder_blocks_opposite_links
      G A B T P Q D hcrit hsep hcomp hind hpart hpq hpd hqd hp hq hd
      (hpair a b ((hE a b).mp hab).2) (hpair c d ((hE c d).mp hcd).2) htriangle
  let F (U : Finset (Fin G.n)) (k : Fin 5) : Prop :=
    if k = 0 then ¬ linked U 1 2 3 6
    else if k = 1 then ¬ linked U 1 2 4 6
    else if k = 2 then ¬ linked U 1 2 5 6
    else if k = 3 then ¬ linked U 3 6 2 4
    else ¬ linked U 3 6 2 5
  have hsplit (P Q : Prop) (h : ¬ (P ∧ Q)) : ¬ P ∨ ¬ Q := by
    by_cases hp : P
    · exact Or.inr (fun hq => h ⟨hp, hq⟩)
    · exact Or.inl hp
  have hcover : ∀ k, F A k ∨ F B k := by
    intro k
    have hk := (by decide : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) k
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · change ¬ linked A 1 2 3 6 ∨ ¬ linked B 1 2 3 6
      apply hsplit
      apply hopp 1 2 3 6 0 4 5 <;> (try dsimp only [E]) <;> decide
    · change ¬ linked A 1 2 4 6 ∨ ¬ linked B 1 2 4 6
      apply hsplit
      apply hopp 1 2 4 6 0 3 5 <;> (try dsimp only [E]) <;> decide
    · change ¬ linked A 1 2 5 6 ∨ ¬ linked B 1 2 5 6
      apply hsplit
      apply hopp 1 2 5 6 0 3 4 <;> (try dsimp only [E]) <;> decide
    · change ¬ linked A 3 6 2 4 ∨ ¬ linked B 3 6 2 4
      apply hsplit
      apply hopp 3 6 2 4 0 1 5 <;> (try dsimp only [E]) <;> decide
    · change ¬ linked A 3 6 2 5 ∨ ¬ linked B 3 6 2 5
      apply hsplit
      apply hopp 3 6 2 5 0 1 4 <;> (try dsimp only [E]) <;> decide
  have hcount (S R : Finset (Fin 7)) (hR : R.card ≤ 2)
      (hS : S.card = 3) (hSR : S ⊆ R) : False := by
    have hle := (Finset.card_le_card hSR).trans hR
    rw [hS] at hle
    exact (by decide : ¬ (3 : ℕ) ≤ 2) hle
  have hpatterns (U : Finset (Fin G.n)) (hU : U ∈ [A,B]) :
      ¬ (F U 1 ∧ F U 4) ∧ ¬ (F U 2 ∧ F U 3) ∧
      ¬ (F U 0 ∧ F U 1 ∧ F U 2) ∧ ¬ (F U 0 ∧ F U 3 ∧ F U 4) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨h1, h4⟩
      exact (by decide : ¬ 3 ≤
        (({1,2,4,6} : Finset (Fin 7)) ∩ {3,6,2,5}).card)
        (hover U hU 1 2 4 6 3 6 2 5 (by decide) (by decide) h1 h4)
    · rintro ⟨h2, h3⟩
      exact (by decide : ¬ 3 ≤
        (({1,2,5,6} : Finset (Fin 7)) ∩ {3,6,2,4}).card)
        (hover U hU 1 2 5 6 3 6 2 4 (by decide) (by decide) h2 h3)
    · rintro ⟨h0, h1, h2⟩
      refine hcount {3,4,5} _ (hcap U hU).1 (by decide) ?_
      intro x hx
      apply Finset.mem_filter.mpr
      refine ⟨(by decide : ({3,4,5} : Finset (Fin 7)) ⊆ {0,3,4,5}) hx, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    · rintro ⟨h0, h3, h4⟩
      refine hcount {1,4,5} _ (hcap U hU).2 (by decide) ?_
      intro x hx
      apply Finset.mem_filter.mpr
      refine ⟨(by decide : ({1,4,5} : Finset (Fin 7)) ⊆ {0,1,4,5}) hx, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rintro ⟨X, Y, hX, hY, hXY, hXt, hYt, hXc, hYc⟩
        apply h0
        refine ⟨Y, X, hY, hX, hXY.symm, ?_, hXt, hYc, hXc⟩
        rw [hYt]
        ext x
        simp [or_comm]
      · exact h3
      · exact h4
  have hclose (U : Finset (Fin G.n)) (hU : U ∈ [A,B]) (i j : Fin 7)
      (hij : (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4))
      (hL : ¬ linked U 1 2 i 6) (hR : ¬ linked U 3 6 2 i) : False := by
    have hi : i = 4 ∨ i = 5 := hij.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hlink : linked U 2 j 3 6 := by
      by_contra hn
      have hn₁ : [1,2,i,6].Nodup := by
        rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
      have hn₂ : [2,j,3,6].Nodup := by
        rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
      have hsmall : ¬ 3 ≤ (({1,2,i,6} : Finset (Fin 7)) ∩ {2,j,3,6}).card := by
        rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
      exact hsmall (hover U hU 1 2 i 6 2 j 3 6 hn₁ hn₂ hL hn)
    have hUT : G.boundary U = T := by
      have hu : U = A ∨ U = B := by simpa using hU
      rcases hu with hu | hu
      · rw [hu, hAT]
      · rw [hu, hBT]
    let ρ (k : Fin 4) : Fin 7 := ([1,i,3,6] : List (Fin 7)).getD k.val 0
    let r (k : Fin 4) : Fin G.n := t (ρ k)
    have hρ : Function.Injective ρ := by
      unfold Function.Injective
      rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> dsimp only [ρ] <;> decide
    have hr : Function.Injective r := fun _ _ h => hρ (hinj h)
    have hsub : Finset.univ.image r ⊆ G.boundary U := by
      rw [hUT]
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact hTi (ρ k)
    have hlabels : Finset.univ \ Finset.univ.image ρ = ({2,j,0} : Finset (Fin 7)) := by
      rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> dsimp only [ρ] <;> decide
    have hrimage : Finset.univ.image r = (Finset.univ.image ρ).image t := by
      rw [Finset.image_image] <;> rfl
    have hrest : G.boundary U \ Finset.univ.image r = {t 2,t j,t 0} := by
      rw [hUT, hrimage, hdiff, hlabels]
      simp
    have hnodup : [t 2,t j,t 0].Nodup := by
      rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          or_false, hinj.eq_iff] <;> decide
    have h2j : (2,j) ∈ E := by
      rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> dsimp only [E] <;> decide
    have h02 : G.graph.Adj (t 0) (t 2) :=
      hadj 0 2 (by decide) (by dsimp only [E]; decide)
    have h36 : ¬ G.graph.Adj (r 2) (r (2 + 1)) := by
      change ¬ G.graph.Adj (t 3) (t 6)
      exact ((hE 3 6).mp (by dsimp only [E]; decide)).2
    obtain ⟨H, hcycle, hinternal, hrim, hcolour⟩ := hpaste U hU i hi hL hR
    have hblocked :=
      CriticalSixRimPairBlockedByTwoReservedColours.critical_six_rim_pair_blocked_by_two_reserved_colours
        G U r H (t 2) (t j) (t 0) 2 hcrit hr hsub hrest hnodup
        ((hE 2 j).mp h2j).2 (Or.inl h02) h36 hcycle hinternal hrim hcolour
    rw [hUT] at hblocked
    exact hblocked hlink
  have hconstraints (K : Fin 5 → Prop) (hK : K ∈ [F A,F B]) :
      ¬ (K 1 ∧ K 4) ∧ ¬ (K 2 ∧ K 3) ∧
      ¬ (K 0 ∧ K 1 ∧ K 2) ∧ ¬ (K 0 ∧ K 3 ∧ K 4) := by
    have hk : K = F A ∨ K = F B := by simpa using hK
    rcases hk with rfl | rfl
    · exact hpatterns A (by simp)
    · exact hpatterns B (by simp)
  obtain ⟨K, hK, hc⟩ := PaperFour.HFive.h_five (F A) (F B) hcover hconstraints
  have hfinish (U : Finset (Fin G.n)) (hU : U ∈ [A,B])
      (h : F U 0 ∧ F U 1 ∧ F U 3 ∨ F U 0 ∧ F U 2 ∧ F U 4) : False := by
    rcases h with ⟨_, h1, h3⟩ | ⟨_, h2, h4⟩
    · exact hclose U hU 4 5 (Or.inl ⟨rfl, rfl⟩) h1 h3
    · exact hclose U hU 5 4 (Or.inr ⟨rfl, rfl⟩) h2 h4
  have hk : K = F A ∨ K = F B := by simpa using hK
  rcases hk with rfl | rfl
  · exact hfinish A (by simp) hc
  · exact hfinish B (by simp) hc

end PaperFour.CriticalSixHfiveCloseFromAlignedPastedRim

#print axioms PaperFour.CriticalSixHfiveCloseFromAlignedPastedRim.critical_six_hfive_close_from_aligned_pasted_rim
