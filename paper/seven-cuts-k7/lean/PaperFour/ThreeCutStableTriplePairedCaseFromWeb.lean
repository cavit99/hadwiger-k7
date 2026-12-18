import PaperFour.Cuts
import PaperFour.CutEquiv
import PaperFour.SmallCutOrder
import PaperFour.AllGlue
import PaperFour.ThreeCutLinkedPattern
import PaperFour.ThreeCutStableTripleFailedRimClose

namespace PaperFour.ThreeCutStableTriplePairedCaseFromWeb
open C21 C21.Graph Finset
open scoped Classical
theorem three_cut_stable_triple_paired_case_from_web : ∀ (G : Graph) (T U P Q : Finset (Fin G.n)) (a b c : Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → a ∉ T → b ∉ T → c ∉ T → ¬ Within G.graph (fun z => z ∉ T) a b → ¬ Within G.graph (fun z => z ∉ T) a c → ¬ Within G.graph (fun z => z ∉ T) b c → T = U ∪ (P ∪ Q) → Disjoint U (P ∪ Q) → Disjoint P Q → U.card = 3 → P.card = 2 → Q.card = 2 → G.graph.IsIndepSet (↑U : Set (Fin G.n)) → G.graph.IsIndepSet (↑P : Set (Fin G.n)) → G.graph.IsIndepSet (↑Q : Set (Fin G.n)) → (∃ p ∈ P, ∃ q ∈ Q, G.graph.Adj p q) → let C := fun v : Fin G.n => (univ : Finset (Fin G.n)).filter (fun x => Within G.graph (fun z => z ∉ T) v x); let linked := fun v : Fin G.n => ∃ X Y : Finset (Fin G.n), X ⊆ C v ∪ T ∧ Y ⊆ C v ∪ T ∧ Disjoint X Y ∧ X ∩ T = P ∧ Y ∩ T = Q ∧ (∀ Z ∈ [X,Y], ∀ x ∈ Z, ∀ y ∈ Z, Within G.graph (fun z => z ∈ Z) x y); (∀ v ∉ T, ¬ linked v → ∃ (r : Fin 4 → Fin G.n) (H : SimpleGraph (Fin G.n)), Function.Injective r ∧ P = {r 0,r 2} ∧ Q = {r 1,r 3} ∧ (∀ i, H.Adj (r i) (r (i + 1))) ∧ (∀ x ∈ C v, ∀ y ∈ C v, G.graph.Adj x y → H.Adj x y) ∧ (∀ x ∈ C v, ∀ i : Fin 4, G.graph.Adj x (r i) → H.Adj x (r i)) ∧ (∀ (B : Finset (Fin 4)) (J : SimpleGraph (Sum (↥(C v)) (↥B))), Nonempty (C21.Model J H) → ∃ k : Sum (↥(C v)) (↥B) → Fin 4, ∀ x y, J.Adj x y → k x ≠ k y)) → False := by
  classical
  intro G T U P Q a b c hCrit hConn hT ha hb hc hab hac hbc hPart hUD hPQ
    hU hP hQ hUI hPI hQI hCross C linked hWeb
  have hC (v x : Fin G.n) :
      x ∈ C v ↔ Within G.graph (fun z => z ∉ T) v x := by
    simp [C]
  have hCut : Cut G T := (CutEquiv.cut_equiv G T).mpr ⟨a, ha, b, hb, hab⟩
  have hMin : ∀ S ⊂ T, ¬ Cut G S := by
    have hex : ∃ n : ℕ, ∃ D : Finset (Fin G.n), D.card = n ∧ Cut G D :=
      ⟨T.card, T, rfl, hCut⟩
    obtain ⟨D, hDcard, hDcut⟩ := Nat.find_spec hex
    have hDmin : ∀ E ⊂ D, ¬ Cut G E := by
      intro E hED hE
      have hle := Nat.find_min' hex ⟨E, rfl, hE⟩
      have hlt := Finset.card_lt_card hED
      omega
    obtain ⟨u, hu, w, hw, huw⟩ := (CutEquiv.cut_equiv G D).mp hDcut
    obtain ⟨A, hA, hBoundary⟩ := Cuts.full_boundary G D hDcut hDmin u hu
    have hwA : w ∉ A := fun hm => huw ((hA w).mp hm)
    have hLower : 7 ≤ (G.boundary A).card := by
      refine hConn.2 A {w} ⟨u, (hA u).mpr (.refl hu)⟩ ⟨w, by simp⟩ ?_
      refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
      · intro x hx hxw
        have he : x = w := Finset.mem_singleton.mp hxw
        exact hwA (he ▸ hx)
      · intro x hx y hy hxy
        have he : y = w := Finset.mem_singleton.mp hy
        rw [he] at hxy
        exact huw (.step ((hA x).mp hx) hxy hw)
    rw [hBoundary, hDcard] at hLower
    intro S hST hS
    have hle := Nat.find_min' hex ⟨S, rfl, hS⟩
    have hlt := Finset.card_lt_card hST
    omega
  have hUT : U ⊆ T := by
    intro x hx
    rw [hPart]
    exact Finset.mem_union.mpr (Or.inl hx)
  have hPT : P ⊆ T := by
    intro x hx
    rw [hPart]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hx)))
  have hQT : Q ⊆ T := by
    intro x hx
    rw [hPart]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hx)))
  have hRest : T \ U = P ∪ Q := by
    ext x
    constructor
    · intro hx
      obtain ⟨ht, hu⟩ := Finset.mem_sdiff.mp hx
      rw [hPart] at ht
      exact (Finset.mem_union.mp ht).resolve_left hu
    · intro hx
      refine Finset.mem_sdiff.mpr ⟨?_, fun hu => Finset.disjoint_left.mp hUD hu hx⟩
      rw [hPart]
      exact Finset.mem_union.mpr (Or.inr hx)
  have hAll (v : Fin G.n) (hv : v ∉ T) : linked v := by
    by_contra hFail
    obtain ⟨r, H, hr, hPr, hQr, hRim, hCC, hCR, hFour⟩ := hWeb v hv hFail
    have hUniv : (univ : Finset (Fin 4)) = ({0, 2} : Finset (Fin 4)) ∪ {1, 3} := by
      decide
    have hImage : (univ : Finset (Fin 4)).image r = T \ U := by
      simp only [hUniv, Finset.image_union, Finset.image_insert, Finset.image_singleton,
        hRest, hPr, hQr]
    obtain ⟨A, hA, hBoundary⟩ := Cuts.full_boundary G T hCut hMin v hv
    have hEq : A = C v := Finset.ext fun x => (hA x).trans (hC v x).symm
    rw [hEq] at hBoundary
    have hNonempty : (C v).Nonempty := ⟨v, (hC v v).mpr (.refl hv)⟩
    have hDisjoint : Disjoint (C v) T := by
      apply Finset.disjoint_left.mpr
      intro x hx
      exact ((hC v x).mp hx).finish
    have hInside : ∀ x ∈ C v, ∀ y ∈ C v,
        Within G.graph (fun z => z ∈ C v) x y := by
      intro x hx y hy
      have hPath (z : Fin G.n) (hz : z ∈ C v) :
          Within G.graph (fun s => s ∈ C v) v z := by
        have hp := (hC v z).mp hz
        clear hz
        induction hp with
        | refl h => exact .refl ((hC v v).mpr (.refl h))
        | step q e hw ih => exact .step ih e ((hC v _).mpr (.step q e hw))
      exact (hPath x hx).reverse.trans (hPath y hy)
    exact ThreeCutStableTripleFailedRimClose.three_cut_stable_triple_failed_rim_close
      G (C v) T U r H hCrit hT hNonempty hDisjoint hBoundary hInside hUT hU hUI
      hr hImage hRim hCC hCR hFour
  have hUP : Disjoint U P := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact Finset.disjoint_left.mp hUD hx (Finset.mem_union.mpr (Or.inl hy))
  have hUQ : Disjoint U Q := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact Finset.disjoint_left.mp hUD hx (Finset.mem_union.mpr (Or.inr hy))
  have hUNonempty : U.Nonempty := Finset.card_pos.mp (by omega)
  have hResidual : T \ (U ∪ P ∪ Q) = ∅ := by
    rw [Finset.union_assoc, ← hPart]
    simp
  have hNoResidual (x : Fin G.n) (hx : x ∈ T \ (U ∪ P ∪ Q)) : False := by
    rw [hResidual] at hx
    simp at hx
  let Pattern := fun (v : Fin G.n) (f : Fin G.n → Fin 6) =>
    (∀ x ∈ C v ∪ T, ∀ y ∈ C v ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
      ∀ x ∈ T, ∀ y ∈ T, f x = f y ↔
        x = y ∨ x ∈ U ∧ y ∈ U ∨ x ∈ P ∧ y ∈ P ∨ x ∈ Q ∧ y ∈ Q
  have getPattern (v w z : Fin G.n) (hv : v ∉ T) (hw : w ∉ T) (hz : z ∉ T)
      (hvw : ¬ Within G.graph (fun s => s ∉ T) v w)
      (hvz : ¬ Within G.graph (fun s => s ∉ T) v z)
      (hwz : ¬ Within G.graph (fun s => s ∉ T) w z) :
      ∃ f, Pattern v f := by
    obtain ⟨X, Y, hX, hY, hXY, hXP, hYQ, hPaths⟩ := hAll w hw
    exact ThreeCutLinkedPattern.three_cut_linked_pattern
      G T U P Q v w z hCrit hConn hT hv hw hz hvw hvz hwz
      hUT hPT hQT hUNonempty hUP hUQ hPQ hP hQ hUI hPI hQI
      (by intro x hx; exact (hNoResidual x hx).elim)
      hCross
      (by intro x hx; exact (hNoResidual x hx).elim)
      X Y hX hY hXY hXP hYQ hPaths
  obtain ⟨f₀, hf₀⟩ := getPattern a b c ha hb hc hab hac hbc
  rcases hf₀ with ⟨hf₀Proper, hf₀Match⟩
  have hColor : G.graph.Colorable 6 := by
    apply AllGlue.component_glue G T f₀
    · intro x hx y hy hxy
      exact hf₀Proper x (Finset.mem_union.mpr (Or.inr hx))
        y (Finset.mem_union.mpr (Or.inr hy)) hxy
    · intro v hv
      have hExists : ∃ f, Pattern v f := by
        by_cases hva : Within G.graph (fun s => s ∉ T) v a
        · exact getPattern v b c hv hb hc
            (fun hvb => hab (hva.reverse.trans hvb))
            (fun hvc => hac (hva.reverse.trans hvc)) hbc
        · by_cases hvb : Within G.graph (fun s => s ∉ T) v b
          · exact getPattern v a c hv ha hc hva
              (fun hvc => hbc (hvb.reverse.trans hvc)) hac
          · exact getPattern v a b hv ha hb hva hvb hab
      obtain ⟨f, hProper, hMatch⟩ := hExists
      refine ⟨f, ?_, ?_⟩
      · have hMem (x : Fin G.n) (hx : x ∈ T ∨ Within G.graph (fun s => s ∉ T) v x) :
            x ∈ C v ∪ T := by
          rw [Finset.mem_union, hC]
          exact hx.symm
        intro x hx y hy hxy
        exact hProper x (hMem x hx) y (hMem y hy) hxy
      · intro x hx y hy
        exact (hMatch x hx y hy).trans (hf₀Match x hx y hy).symm
  first
  | exact hCrit.1 hColor
  | exact hCrit.not_colorable hColor
  | exact hCrit.notColorable hColor
  | exact hCrit.2.1 hColor
  | exact hCrit.2 hColor
  | exact ((C21.Graph.critical_iff_paper2 G).mp hCrit).1 hColor
  | unfold SevenColour.CriticalAt at hCrit
    aesop

end PaperFour.ThreeCutStableTriplePairedCaseFromWeb

#print axioms PaperFour.ThreeCutStableTriplePairedCaseFromWeb.three_cut_stable_triple_paired_case_from_web
