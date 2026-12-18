import PaperFour.CutFailureWheelFromPublishedWeb
import PaperFour.ThreeCutRepresentativeCoverage
import PaperFour.FourVertexSplitOrTwoPairs
import PaperFour.ThreeCutSplitContradiction
import PaperFour.ThreeCutStableTriplePairedCaseFromWeb
import PaperFour.SmallFourMinorOrComplementSquare
import PaperFour.ThreeCutShortFourMinor
import PaperFour.CriticalSixNoSevenAtCut
import PaperFour.ThreeCutSquareCliqueRemainderClose
import PaperFour.ThreeCutSquareCloseUsingOneMatching

namespace PaperFour.CriticalSixNoThreeCutComponentsWithCertifiedWeb
open C21 C21.Graph Finset
open scoped Classical
theorem critical_six_no_three_cut_components_with_certified_web : ∀ (G : Graph) (T : Finset (Fin G.n)), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → PaperFour.Cut G T → let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val); let planar := fun (Z : Type) (J : SimpleGraph Z) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) J ∧ ¬ C21.IsMinor K33 J; let cone := fun (H : SimpleGraph (Fin G.n)) (S : Finset (Fin G.n)) => SimpleGraph.fromRel (fun x y : Option (Fin G.n) => (∃ u v : Fin G.n, x = some u ∧ y = some v ∧ H.Adj u v) ∨ (x = none ∧ ∃ u ∈ S, y = some u)); (∀ (U : Finset (Fin G.n)) (J : SimpleGraph (Fin G.n)) (r : Fin 4 → Fin G.n), Function.Injective r → (∀ i : Fin 4, r i ∈ U) → (∀ x y : Fin G.n, J.Adj x y → x ∈ U ∧ y ∈ U) → ¬ (∃ X Y : Finset (Fin G.n), X ⊆ U ∧ Y ⊆ U ∧ Disjoint X Y ∧ r 0 ∈ X ∧ r 2 ∈ X ∧ r 1 ∈ Y ∧ r 3 ∈ Y ∧ (∀ Z ∈ [X,Y], ∀ x ∈ Z, ∀ y ∈ Z, Within J (fun z => z ∈ Z) x y)) → ∃ (V : Finset (Fin G.n)) (H K : SimpleGraph (Fin G.n)) (P : Finset (Fin G.n) → Finset (Fin G.n)), (univ : Finset (Fin 4)).image r ⊆ V ∧ V ⊆ U ∧ (∀ i : Fin 4, H.Adj (r i) (r (i + 1))) ∧ planar (Option (Fin G.n)) (cone H ((univ : Finset (Fin 4)).image r)) ∧ (∀ x y : Fin G.n, J.Adj x y → K.Adj x y) ∧ (∀ F ∈ V.powersetCard 3, P F ⊆ U \ V) ∧ (∀ F ∈ V.powersetCard 3, ∀ D ∈ V.powersetCard 3, F ≠ D → Disjoint (P F) (P D)) ∧ (∀ x ∈ U \ V, ∃ F ∈ V.powersetCard 3, x ∈ P F) ∧ (∀ x y : Fin G.n, K.Adj x y → (x ∈ V ∧ y ∈ V ∧ H.Adj x y) ∨ ∃ F ∈ V.powersetCard 3, (x ∈ P F ∧ y ∈ P F ∪ F) ∨ (y ∈ P F ∧ x ∈ P F ∪ F))) → (∀ (H : SimpleGraph (Fin G.n)) (W : Finset (Fin G.n)), planar (Option (Fin G.n)) (cone H W) → ∀ (V : Type) [Fintype V] (J : SimpleGraph V), Nonempty (C21.Model J H) → ∃ k : V → Fin 4, ∀ x y : V, J.Adj x y → k x ≠ k y) → ∀ a ∉ T, ∀ b ∉ T, ∀ c ∉ T, Within G.graph (fun z => z ∉ T) a b ∨ Within G.graph (fun z => z ∉ T) a c ∨ Within G.graph (fun z => z ∉ T) b c := by
  intro G T hcrit hk hT hcut K33 planar cone hweb h4c a ha b hb c hc
  by_contra hnot
  have hab : ¬ Within G.graph (fun z => z ∉ T) a b := fun h => hnot (Or.inl h)
  have hac : ¬ Within G.graph (fun z => z ∉ T) a c := fun h => hnot (Or.inr (Or.inl h))
  have hbc : ¬ Within G.graph (fun z => z ∉ T) b c := fun h => hnot (Or.inr (Or.inr h))
  have hwithin_right : ∀ {P : Fin G.n → Prop} {x y : Fin G.n},
      Within G.graph P x y → P y := by
    intro P x y h
    cases h with
    | refl hy => exact hy
    | step _ _ hy => exact hy
  have hwithin_symm : ∀ {P : Fin G.n → Prop} {x y : Fin G.n},
      Within G.graph P x y → Within G.graph P y x := by
    intro P x y h
    induction h with
    | refl hy => exact Within.refl hy
    | step hxy hyz hbz ih =>
        exact (Within.step (Within.refl hbz) hyz.symm (hwithin_right hxy)).trans ih
  let r3 : Fin 3 → Fin G.n := ![a, b, c]
  have hr3_not : ∀ i : Fin 3, r3 i ∉ T := by
    intro i
    fin_cases i <;> assumption
  have hr3_sep : ∀ i j : Fin 3, i ≠ j → ¬ Within G.graph (fun z => z ∉ T) (r3 i) (r3 j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hab
    · exact hac
    · exact fun h => hab (hwithin_symm h)
    · exact absurd rfl hij
    · exact hbc
    · exact fun h => hac (hwithin_symm h)
    · exact fun h => hbc (hwithin_symm h)
    · exact absurd rfl hij
  have hcov_all :=
    PaperFour.ThreeCutRepresentativeCoverage.three_cut_representative_coverage
      G T r3 hcrit hk hT hr3_not hr3_sep
  dsimp only at hcov_all
  rcases hcov_all with ⟨hcov, hsep⟩
  let C : Fin G.n → Finset (Fin G.n) := fun v =>
    (univ : Finset (Fin G.n)).filter (fun x => Within G.graph (fun z => z ∉ T) v x)
  have hwheel : ∀ (r : Fin 4 → Fin G.n), Function.Injective r →
      (univ : Finset (Fin 4)).image r ⊆ T →
      ∀ v ∉ T,
      ¬ (∃ X Y : Finset (Fin G.n),
          X ⊆ C v ∪ T ∧ Y ⊆ C v ∪ T ∧ Disjoint X Y ∧
          X ∩ T = {r 0, r 2} ∧ Y ∩ T = {r 1, r 3} ∧
          ∀ Z ∈ [X, Y], ∀ x ∈ Z, ∀ y ∈ Z, Within G.graph (fun z => z ∈ Z) x y) →
      ∃ H : SimpleGraph (Fin G.n),
        (∀ i : Fin 4, H.Adj (r i) (r (i + 1))) ∧
        (∀ x ∈ C v, ∀ y ∈ C v, G.graph.Adj x y → H.Adj x y) ∧
        (∀ x ∈ C v, ∀ i : Fin 4, G.graph.Adj x (r i) → H.Adj x (r i)) ∧
        (∀ (B : Finset (Fin 4)) (J : SimpleGraph (Sum (↥(C v)) (↥B))),
          Nonempty (C21.Model J H) →
          ∃ k : Sum (↥(C v)) (↥B) → Fin 4, ∀ x y, J.Adj x y → k x ≠ k y) := by
    intro r hr_inj hr_sub v hvT hnotlinked
    obtain ⟨i, hi⟩ := (hcov v).mp hvT
    have hCi : C v = C (r3 i) := by
      ext x
      simp only [C, mem_filter, mem_univ, true_and] at hi ⊢
      constructor
      · intro hvx
        exact hi.trans hvx
      · intro hix
        exact (hwithin_symm hi).trans hix
    let j : Fin 3 := if i = 0 then 1 else 0
    have hij : i ≠ j := by
      fin_cases i <;> decide
    let B : Finset (Fin G.n) :=
      (univ : Finset (Fin G.n)).filter (fun x => Within G.graph (fun z => z ∉ T) (r3 j) x)
    have hsepB : G.Separated (C v) B := by
      rw [hCi]
      exact hsep i j hij
    have hBne : B.Nonempty := by
      refine ⟨r3 j, ?_⟩
      simp only [B, mem_filter, mem_univ, true_and]
      exact Within.refl (hr3_not j)
    have hdisj : Disjoint (C v) T := by
      rw [disjoint_left]
      intro x hx hxT
      simp only [C, mem_filter, mem_univ, true_and] at hx
      exact hwithin_right hx hxT
    have hbd : G.boundary (C v) ⊆ T := by
      intro y hy
      simp only [C21.Graph.boundary, C21.vertexBoundary, mem_filter, mem_univ, true_and] at hy
      rcases hy with ⟨hyC, x, hxC, hxy⟩
      by_contra hyT
      apply hyC
      simp only [C, mem_filter, mem_univ, true_and] at hxC ⊢
      exact Within.step hxC hxy hyT
    have hplanar :=
      PaperFour.CutFailureWheelFromPublishedWeb.cut_failure_wheel_from_published_web
        G (C v) B T r hk hT hr_inj hr_sub hdisj hbd hsepB hBne hnotlinked hweb
    dsimp only at hplanar
    let W := (univ : Finset (Fin 4)).image r
    let U := C v ∪ W
    let H₀ : SimpleGraph (Fin G.n) := SimpleGraph.fromRel
      (fun x y : Fin G.n =>
        (x ∈ U ∧ y ∈ U ∧ G.graph.Adj x y ∧ (x ∈ C v ∨ y ∈ C v)) ∨
        ∃ k : Fin 4, x = r k ∧ y = r (k + 1))
    refine ⟨H₀, ?_, ?_, ?_, ?_⟩
    · intro k
      rw [SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl (Or.inr ⟨k, rfl, rfl⟩)⟩
      intro hEq
      have hkEq : k = k + 1 := hr_inj hEq
      revert hkEq
      fin_cases k <;> decide
    · intro x hx y hy hxy
      rw [SimpleGraph.fromRel_adj]
      refine ⟨G.graph.ne_of_adj hxy, Or.inl (Or.inl ⟨?_, ?_, hxy, Or.inl hx⟩)⟩
      · exact mem_union_left W hx
      · exact mem_union_left W hy
    · intro x hx k hxk
      rw [SimpleGraph.fromRel_adj]
      refine ⟨G.graph.ne_of_adj hxk, Or.inl (Or.inl ⟨?_, ?_, hxk, Or.inl hx⟩)⟩
      · exact mem_union_left W hx
      · exact mem_union_right (C v) (mem_image_of_mem r (mem_univ k))
    · intro B' J hM
      exact h4c H₀ W hplanar (Sum (↥(C v)) (↥B')) J hM
  by_cases hI : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2
  · rcases PaperFour.SmallFourMinorOrComplementSquare.small_four_minor_or_complement_square
        G T hT hI with
      ⟨R, hRT, hRcard, hM⟩ | ⟨x₀, x₁, x₂, x₃, hnodup, hsubT, h01, h12, h23, h30⟩
    · have h7 : C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph :=
        PaperFour.ThreeCutShortFourMinor.three_cut_short_four_minor
          G T R a b c hk hT ha hb hc hab hac hbc hRT hRcard hM
      exact PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut
        G T hcrit hT hcut h7
    · have h01_ne : x₀ ≠ x₁ := (SimpleGraph.compl_adj _ _ _).mp h01 |>.1
      have h12_ne : x₁ ≠ x₂ := (SimpleGraph.compl_adj _ _ _).mp h12 |>.1
      have h23_ne : x₂ ≠ x₃ := (SimpleGraph.compl_adj _ _ _).mp h23 |>.1
      have h30_ne : x₃ ≠ x₀ := (SimpleGraph.compl_adj _ _ _).mp h30 |>.1
      have h02_ne : x₀ ≠ x₂ := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
        exact hnodup.1.2.1
      have h13_ne : x₁ ≠ x₃ := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
        exact hnodup.2.1.2
      let P : Finset (Fin G.n) := {x₀, x₁}
      let Q : Finset (Fin G.n) := {x₂, x₃}
      have hPT : P ⊆ T := by
        intro x hx
        apply hsubT
        simp only [P, mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp
      have hQT : Q ⊆ T := by
        intro x hx
        apply hsubT
        simp only [Q, mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp
      have hP2 : P.card = 2 := card_pair h01_ne
      have hQ2 : Q.card = 2 := card_pair h23_ne
      have hPQdisj : Disjoint P Q := by
        rw [disjoint_left]
        intro x hxP hxQ
        simp only [P, Q, mem_insert, mem_singleton] at hxP hxQ
        rcases hxP with rfl | rfl <;> rcases hxQ with h | h
        · exact h02_ne h
        · exact h30_ne h.symm
        · exact h12_ne h
        · exact h13_ne h
      have hPind : G.graph.IsIndepSet (↑P : Set (Fin G.n)) := by
        intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, P] at hx hy
        have hn01 : ¬ G.graph.Adj x₀ x₁ := (SimpleGraph.compl_adj _ _ _).mp h01 |>.2
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hn01
        · exact fun h => hn01 h.symm
        · exact (hxy rfl).elim
      have hQind : G.graph.IsIndepSet (↑Q : Set (Fin G.n)) := by
        intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Q] at hx hy
        have hn23 : ¬ G.graph.Adj x₂ x₃ := (SimpleGraph.compl_adj _ _ _).mp h23 |>.2
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hn23
        · exact fun h => hn23 h.symm
        · exact (hxy rfl).elim
      by_cases hcl : ∀ x ∈ T \ (P ∪ Q), ∀ y ∈ T \ (P ∪ Q), x ≠ y → G.graph.Adj x y
      · exact PaperFour.ThreeCutSquareCliqueRemainderClose.three_cut_square_clique_remainder_close
          G T P Q a b c hcrit hk hT ha hb hc hab hac hbc hPT hQT hP2 hQ2 hPQdisj hPind hQind hcl
      · push Not at hcl
        rcases hcl with ⟨u, hu, v, hv, huv_ne, huv_nadj⟩
        let U : Finset (Fin G.n) := {u, v}
        have hU2 : U.card = 2 := card_pair huv_ne
        have hUsub : U ⊆ T \ (P ∪ Q) := by
          intro x hx
          simp only [U, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hUPQdisj : Disjoint U (P ∪ Q) := by
          rw [disjoint_left]
          intro x hxU
          exact (mem_sdiff.mp (hUsub hxU)).2
        have hUind : G.graph.IsIndepSet (↑U : Set (Fin G.n)) := by
          intro x hx y hy hxy
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, U] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · exact huv_nadj
          · exact fun h => huv_nadj h.symm
          · exact (hxy rfl).elim
        have hPQ_sub : P ∪ Q ⊆ T := union_subset hPT hQT
        have hPQ_card : (P ∪ Q).card = 4 := by
          rw [card_union_of_disjoint hPQdisj, hP2, hQ2]
        have hrem_card : ((T \ (P ∪ Q)) \ U).card = 1 := by
          rw [card_sdiff_of_subset hUsub, card_sdiff_of_subset hPQ_sub, hT, hPQ_card, hU2]
        obtain ⟨z, hz_eq⟩ := card_eq_one.mp hrem_card
        have hz_mem : z ∈ (T \ (P ∪ Q)) \ U := by
          rw [hz_eq]
          exact mem_singleton_self z
        have hzT : z ∈ T := (mem_sdiff.mp (mem_sdiff.mp hz_mem).1).1
        have hz_not : z ∉ U ∪ P ∪ Q := by
          intro h
          simp only [mem_union] at h
          rcases h with (hU | hP) | hQ
          · exact (mem_sdiff.mp hz_mem).2 hU
          · exact (mem_sdiff.mp (mem_sdiff.mp hz_mem).1).2 (mem_union_left Q hP)
          · exact (mem_sdiff.mp (mem_sdiff.mp hz_mem).1).2 (mem_union_right P hQ)
        have hT_eq : T = U ∪ P ∪ Q ∪ {z} := by
          ext w
          constructor
          · intro hwT
            by_cases hwPQ : w ∈ P ∪ Q
            · rcases mem_union.mp hwPQ with hwP | hwQ
              · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hwP))
              · exact mem_union_left _ (mem_union_right _ hwQ)
            · by_cases hwU : w ∈ U
              · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hwU))
              · have hw_rem : w ∈ (T \ (P ∪ Q)) \ U :=
                  mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hwT, hwPQ⟩, hwU⟩
                rw [hz_eq, mem_singleton] at hw_rem
                subst hw_rem
                exact mem_union_right _ (mem_singleton_self w)
          · intro hw
            simp only [mem_union, mem_singleton] at hw
            rcases hw with ((hwU | hwP) | hwQ) | rfl
            · exact (mem_sdiff.mp (hUsub hwU)).1
            · exact hPT hwP
            · exact hQT hwQ
            · exact hzT
        let r : Fin 4 → Fin G.n := fun i => match i with
          | 0 => x₀ | 1 => x₂ | 2 => x₁ | 3 => x₃
        have hr_inj : Function.Injective r := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp only [r] at hij
          · rfl
          · exact absurd hij h02_ne
          · exact absurd hij h01_ne
          · exact absurd hij h30_ne.symm
          · exact absurd hij h02_ne.symm
          · rfl
          · exact absurd hij h12_ne.symm
          · exact absurd hij h23_ne
          · exact absurd hij h01_ne.symm
          · exact absurd hij h12_ne
          · rfl
          · exact absurd hij h13_ne
          · exact absurd hij h30_ne
          · exact absurd hij h23_ne.symm
          · exact absurd hij h13_ne.symm
          · rfl
        have hr_sub : (univ : Finset (Fin 4)).image r ⊆ T := by
          intro x hx
          rcases mem_image.mp hx with ⟨i, _, rfl⟩
          fin_cases i <;> apply hsubT <;> simp only [r, mem_insert, mem_singleton] <;> tauto
        have hlinked_close :
            ∀ v' ∈ ([a, b, c] : List (Fin G.n)),
              ¬ (∃ X Y : Finset (Fin G.n),
                  X ⊆ C v' ∪ T ∧ Y ⊆ C v' ∪ T ∧ Disjoint X Y ∧
                  X ∩ T = P ∧ Y ∩ T = Q ∧
                  ∀ S ∈ [X, Y], ∀ x ∈ S, ∀ y ∈ S, Within G.graph (fun w => w ∈ S) x y) →
              ∃ (r' : Fin 4 → Fin G.n) (H : SimpleGraph (Fin G.n)),
                Function.Injective r' ∧ P = {r' 0, r' 2} ∧ Q = {r' 1, r' 3} ∧
                (∀ i : Fin 4, H.Adj (r' i) (r' (i + 1))) ∧
                (∀ x ∈ C v', ∀ y ∈ C v', G.graph.Adj x y → H.Adj x y) ∧
                (∀ x ∈ C v', ∀ i : Fin 4, G.graph.Adj x (r' i) → H.Adj x (r' i)) ∧
                (∀ (I : Finset (Fin 4)) (J : SimpleGraph (Sum (↥(C v')) (↥I))),
                  Nonempty (C21.Model J H) →
                  ∃ h : Sum (↥(C v')) (↥I) → Fin 4,
                    ∀ x y : Sum (↥(C v')) (↥I), J.Adj x y → h x ≠ h y) := by
          intro v' hv' hnl
          have hv'T : v' ∉ T := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl | rfl <;> assumption
          have hPeq : P = {r 0, r 2} := rfl
          have hQeq : Q = {r 1, r 3} := rfl
          have hnl' : ¬ (∃ X Y : Finset (Fin G.n),
              X ⊆ C v' ∪ T ∧ Y ⊆ C v' ∪ T ∧ Disjoint X Y ∧
              X ∩ T = {r 0, r 2} ∧ Y ∩ T = {r 1, r 3} ∧
              ∀ Z ∈ [X, Y], ∀ x ∈ Z, ∀ y ∈ Z, Within G.graph (fun w => w ∈ Z) x y) := by
            simpa only [← hPeq, ← hQeq] using hnl
          obtain ⟨H, hH1, hH2, hH3, hH4⟩ := hwheel r hr_inj hr_sub v' hv'T hnl'
          exact ⟨r, H, hr_inj, hPeq, hQeq, hH1, hH2, hH3, hH4⟩
        exact PaperFour.ThreeCutSquareCloseUsingOneMatching.three_cut_square_close_using_one_matching
          G T U a b c x₀ x₁ x₂ x₃ z hcrit hk hT ha hb hc hab hac hbc hI hnodup h01 h12 h23 h30
          hT_eq hU2 hUPQdisj hz_not hUind hlinked_close
  · push Not at hI
    rcases hI with ⟨I, hIT, hIind, hIcard⟩
    obtain ⟨U, hUI, hUcard⟩ := Finset.exists_subset_card_eq hIcard
    have hUT : U ⊆ T := hUI.trans hIT
    have hUind : G.graph.IsIndepSet (↑U : Set (Fin G.n)) :=
      hIind.mono (Finset.coe_subset.mpr hUI)
    have hTU_card : (T \ U).card = 4 := by
      rw [card_sdiff_of_subset hUT, hT, hUcard]
    rcases PaperFour.FourVertexSplitOrTwoPairs.four_vertex_split_or_two_pairs
        G (T \ U) hTU_card with
      ⟨P, K, hPne, hPKdisj, hPKeq, hPind, hKcl⟩ |
      ⟨P, Q, hP2, hQ2, hPQdisj, hPQeq, hPind, hQind, hPQadj⟩
    · have hUPK : U ∪ P ∪ K = T := by
        rw [union_assoc, hPKeq, union_sdiff_of_subset hUT]
      have hUTdisj : Disjoint U (T \ U) := disjoint_sdiff_self_right
      have hUPdisj : Disjoint U P := by
        refine disjoint_of_subset_right ?_ hUTdisj
        rw [← hPKeq]
        exact subset_union_left
      have hUKdisj : Disjoint U K := by
        refine disjoint_of_subset_right ?_ hUTdisj
        rw [← hPKeq]
        exact subset_union_right
      exact PaperFour.ThreeCutSplitContradiction.three_cut_split_contradiction
        G T U P K a b c hcrit hk hT ha hb hc hab hac hbc hUPK hUPdisj hUKdisj hPKdisj
        hUcard hPne hUind hPind hKcl
    · have hTeq : T = U ∪ (P ∪ Q) := by
        rw [hPQeq, union_sdiff_of_subset hUT]
      have hUPQdisj : Disjoint U (P ∪ Q) := by
        rw [hPQeq]
        exact disjoint_sdiff_self_right
      obtain ⟨p0, p2, hp02, rfl⟩ := card_eq_two.mp hP2
      obtain ⟨q1, q3, hq13, rfl⟩ := card_eq_two.mp hQ2
      let r : Fin 4 → Fin G.n := fun i => match i with
        | 0 => p0 | 1 => q1 | 2 => p2 | 3 => q3
      have hpq_ne : p0 ≠ q1 ∧ p0 ≠ q3 ∧ p2 ≠ q1 ∧ p2 ≠ q3 := by
        have hdis := disjoint_left.mp hPQdisj
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact fun h => hdis (mem_insert_self p0 {p2}) (by rw [h]; exact mem_insert_self q1 {q3})
        · exact fun h => hdis (mem_insert_self p0 {p2}) (by rw [h]; exact mem_insert_of_mem (mem_singleton_self q3))
        · exact fun h => hdis (mem_insert_of_mem (mem_singleton_self p2)) (by rw [h]; exact mem_insert_self q1 {q3})
        · exact fun h => hdis (mem_insert_of_mem (mem_singleton_self p2)) (by rw [h]; exact mem_insert_of_mem (mem_singleton_self q3))
      have hr_inj : Function.Injective r := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp only [r] at hij
        · rfl
        · exact absurd hij hpq_ne.1
        · exact absurd hij hp02
        · exact absurd hij hpq_ne.2.1
        · exact absurd hij hpq_ne.1.symm
        · rfl
        · exact absurd hij hpq_ne.2.2.1.symm
        · exact absurd hij hq13
        · exact absurd hij hp02.symm
        · exact absurd hij hpq_ne.2.2.1
        · rfl
        · exact absurd hij hpq_ne.2.2.2
        · exact absurd hij hpq_ne.2.1.symm
        · exact absurd hij hq13.symm
        · exact absurd hij hpq_ne.2.2.2.symm
        · rfl
      have hr_sub : (univ : Finset (Fin 4)).image r ⊆ T := by
        intro x hx
        rcases mem_image.mp hx with ⟨i, _, rfl⟩
        have hxPQ : r i ∈ ({p0, p2} : Finset (Fin G.n)) ∪ {q1, q3} := by
          fin_cases i <;> simp only [r, mem_union, mem_insert, mem_singleton] <;> tauto
        rw [hPQeq] at hxPQ
        exact sdiff_subset hxPQ
      have hlinked_close :
          ∀ v ∉ T,
            ¬ (∃ X Y : Finset (Fin G.n),
                X ⊆ C v ∪ T ∧ Y ⊆ C v ∪ T ∧ Disjoint X Y ∧
                X ∩ T = {p0, p2} ∧ Y ∩ T = {q1, q3} ∧
                ∀ Z ∈ [X, Y], ∀ x ∈ Z, ∀ y ∈ Z, Within G.graph (fun z => z ∈ Z) x y) →
            ∃ (r' : Fin 4 → Fin G.n) (H : SimpleGraph (Fin G.n)),
              Function.Injective r' ∧ ({p0, p2} : Finset (Fin G.n)) = {r' 0, r' 2} ∧
              ({q1, q3} : Finset (Fin G.n)) = {r' 1, r' 3} ∧
              (∀ i, H.Adj (r' i) (r' (i + 1))) ∧
              (∀ x ∈ C v, ∀ y ∈ C v, G.graph.Adj x y → H.Adj x y) ∧
              (∀ x ∈ C v, ∀ i : Fin 4, G.graph.Adj x (r' i) → H.Adj x (r' i)) ∧
              (∀ (B : Finset (Fin 4)) (J : SimpleGraph (Sum (↥(C v)) (↥B))),
                Nonempty (C21.Model J H) →
                ∃ k : Sum (↥(C v)) (↥B) → Fin 4, ∀ x y, J.Adj x y → k x ≠ k y) := by
        intro v hvT hnl
        have hPeq : ({p0, p2} : Finset (Fin G.n)) = {r 0, r 2} := rfl
        have hQeq : ({q1, q3} : Finset (Fin G.n)) = {r 1, r 3} := rfl
        have hnl' : ¬ (∃ X Y : Finset (Fin G.n),
            X ⊆ C v ∪ T ∧ Y ⊆ C v ∪ T ∧ Disjoint X Y ∧
            X ∩ T = {r 0, r 2} ∧ Y ∩ T = {r 1, r 3} ∧
            ∀ Z ∈ [X, Y], ∀ x ∈ Z, ∀ y ∈ Z, Within G.graph (fun z => z ∈ Z) x y) := by
          simpa only [← hPeq, ← hQeq] using hnl
        obtain ⟨H, hH1, hH2, hH3, hH4⟩ := hwheel r hr_inj hr_sub v hvT hnl'
        exact ⟨r, H, hr_inj, hPeq, hQeq, hH1, hH2, hH3, hH4⟩
      exact PaperFour.ThreeCutStableTriplePairedCaseFromWeb.three_cut_stable_triple_paired_case_from_web
        G T U {p0, p2} {q1, q3} a b c hcrit hk hT ha hb hc hab hac hbc hTeq hUPQdisj hPQdisj
        hUcard hP2 hQ2 hUind hPind hQind hPQadj hlinked_close

end PaperFour.CriticalSixNoThreeCutComponentsWithCertifiedWeb

#print axioms PaperFour.CriticalSixNoThreeCutComponentsWithCertifiedWeb.critical_six_no_three_cut_components_with_certified_web
