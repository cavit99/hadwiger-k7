import PaperFour.CriticalSixCertifiedFourRimOverlap
import PaperFour.CriticalSixRootTableGoodFromOrderedFailures
import PaperFour.CertifiedWheelMinorFourColour

namespace PaperFour.CriticalSixRootTableGoodFromCertifiedWheels
open C21 C21.Graph Finset
open scoped Classical
private def failureOrder (a b c d : Fin 7) (i : Fin 4) : Fin 7 :=
  if i = 0 then a else if i = 1 then c else if i = 2 then b else d

private theorem failureOrder_injective (a b c d : Fin 7)
    (hn : [a, b, c, d].Nodup) : Function.Injective (failureOrder a b c d) := by
  have ha := (List.nodup_cons.mp hn).1
  have hb := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
  have hc := (List.nodup_cons.mp
    (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2).1
  have hab : a ≠ b := fun h => ha (by simp [h])
  have hac : a ≠ c := fun h => ha (by simp [h])
  have had : a ≠ d := fun h => ha (by simp [h])
  have hbc : b ≠ c := fun h => hb (by simp [h])
  have hbd : b ≠ d := fun h => hb (by simp [h])
  have hcd : c ≠ d := fun h => hc (by simp [h])
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | norm_num [failureOrder, hab, hac, had, hbc, hbd, hcd,
        Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd,
        Ne.symm hcd] at h

private theorem failureOrder_image (a b c d : Fin 7) :
    (univ : Finset (Fin 4)).image (failureOrder a b c d) = {a, b, c, d} := by
  ext v
  constructor
  · intro hv
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
    rw [← hi]
    fin_cases i <;> norm_num [failureOrder]
  · intro hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h | h
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h.symm⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, h.symm⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, h.symm⟩
    · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, h.symm⟩

private theorem fromRel_of_ne_of_rel {V : Type} {rel : V → V → Prop}
    {x y : V} (hne : x ≠ y) (h : rel x y) : (SimpleGraph.fromRel rel).Adj x y := by
  first
  | exact ⟨hne, Or.inl h⟩
  | exact ⟨Or.inl h, hne⟩

theorem critical_six_root_table_good_from_certified_wheels : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (f : Fin 7 → Fin 7 → Bool), SevenColour.CriticalAt 6 G → KConnected 7 G → G.Separated A B → B.Nonempty → 2 ≤ A.card → G.boundary A = T → T.card = 7 → Function.Injective t → (∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x) → (∀ i j : Fin 7, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → let linked := fun (a b c d : Fin 7) => ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧ X ⊆ insert (t a) (insert (t b) A) ∧ Y ⊆ insert (t c) (insert (t d) A) ∧ (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z : Fin G.n => z ∈ X) x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z : Fin G.n => z ∈ Y) x y); let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val); let planar := fun (V : Type) (J : SimpleGraph V) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) J ∧ ¬ C21.IsMinor K33 J; let host := fun (C : Finset (Fin G.n)) (s : Fin 4 → Fin G.n) => let S := (univ : Finset (Fin 4)).image s; let U := C ∪ S; SimpleGraph.fromRel (fun x y : Fin G.n => (x ∈ U ∧ y ∈ U ∧ G.graph.Adj x y ∧ (x ∈ C ∨ y ∈ C)) ∨ ∃ i : Fin 4, x = s i ∧ y = s (i + 1)); let wheel := fun (C : Finset (Fin G.n)) (s : Fin 4 → Fin G.n) => SimpleGraph.fromRel (fun x y : Option (Fin G.n) => (∃ u v : Fin G.n, x = some u ∧ y = some v ∧ (host C s).Adj u v) ∨ (x = none ∧ ∃ u ∈ (univ : Finset (Fin 4)).image s, y = some u)); (∀ r : Fin 4 → Fin 7, Function.Injective r → ¬ linked (r 0) (r 2) (r 1) (r 3) → planar (Option (Fin G.n)) (wheel A (fun i : Fin 4 => t (r i)))) → (∀ (C : Finset (Fin G.n)) (s : Fin 4 → Fin G.n), Function.Injective s → Disjoint C ((univ : Finset (Fin 4)).image s) → planar (Option (Fin G.n)) (wheel C s) → let d := fun x : Fin G.n => (C ∩ G.neighbours x).card; (∑ x ∈ C, d x) + 2 * (∑ x ∈ (univ : Finset (Fin 4)).image s, d x) ≤ 6 * C.card + 2) → (∀ (V : Type) [Fintype V] (J : SimpleGraph V), planar V J → ∃ k : V → Fin 4, ∀ x y : V, J.Adj x y → k x ≠ k y) → (∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ linked a b c d → f i j = true → [a,b,c,d].any (f k) = false ∧ f a c = false ∧ f a d = false ∧ f b c = false ∧ f b d = false) ∧ (∀ a b c d : Fin 7, [a,b,c,d].Nodup → ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) → linked a b c d ∧ linked a c b d ∧ linked a d b c → let R := ([a,b,c,d] : List (Fin 7)).toFinset; ∃ M : C21.Model (⊤ : SimpleGraph (↥R)) G.graph, (∀ i : ↥R, M.bag i (t i.val)) ∧ (∀ (i : ↥R) (x : Fin G.n), M.bag i x → x ∈ A ∪ R.image t)) := by
  classical
  intro G A B T t f hcrit hconn hsep hB hA hAT hT ht hroots hf
  intro linked K33 planar host wheel hfailed heuler hcolour
  have hmem (x : Fin G.n) : x ∈ G.boundary A ↔ ∃ i : Fin 7, t i = x := by
    rw [hAT]
    exact hroots x
  have hcard : (G.boundary A).card = 7 := hAT.symm ▸ hT
  have hsub (r : Fin 4 → Fin 7) :
      (univ : Finset (Fin 4)).image (t ∘ r) ⊆ G.boundary A := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    exact (hmem x).2 ⟨r i, hi⟩
  have hcert (a b c d : Fin 7) (hn : [a, b, c, d].Nodup)
      (hbad : ¬ linked a b c d) :
      planar (Option (Fin G.n)) (wheel A (t ∘ failureOrder a b c d)) :=
    hfailed _ (failureOrder_injective a b c d hn) hbad
  have himage (a b c d : Fin 7) :
      (univ : Finset (Fin 4)).image (t ∘ failureOrder a b c d) =
        ({a, b, c, d} : Finset (Fin 7)).image t := by
    rw [← failureOrder_image a b c d, Finset.image_image]
  have hinter (S U : Finset (Fin 7)) :
      S.image t ∩ U.image t = (S ∩ U).image t := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨i, hi, hvi⟩, ⟨j, hj, hvj⟩⟩
      have hij : i = j := ht (hvi.trans hvj.symm)
      exact ⟨i, ⟨hi, hij.symm ▸ hj⟩, hvi⟩
    · rintro ⟨i, ⟨hi, hui⟩, hvi⟩
      exact ⟨⟨i, hi, hvi⟩, ⟨i, hui, hvi⟩⟩
  refine CriticalSixRootTableGoodFromOrderedFailures.critical_six_root_table_good_from_ordered_failures
    G A t f hcrit ht hmem hf ?_ ?_
  · intro a b c d i j k hn hbad
    have hn₄ : [a, b, c, d].Nodup := by
      simp [List.nodup_cons, not_or] at hn ⊢ <;> tauto
    let r := failureOrder a b c d
    have hr : Function.Injective r := failureOrder_injective a b c d hn₄
    have hp : planar (Option (Fin G.n)) (wheel A (t ∘ r)) :=
      hcert a b c d hn₄ hbad
    refine ⟨r, host A (t ∘ r), hr, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro l
      have hl : l ≠ l + 1 := by fin_cases l <;> decide
      have hne : t (r l) ≠ t (r (l + 1)) := fun h => hl (hr (ht h))
      exact fromRel_of_ne_of_rel hne (Or.inr ⟨l, rfl, rfl⟩)
    · intro x hx y hy hxy
      exact fromRel_of_ne_of_rel hxy.ne
        (Or.inl ⟨Finset.mem_union.mpr (Or.inl hx),
          Finset.mem_union.mpr (Or.inl hy), hxy, Or.inl hx⟩)
    · intro x hx l hxl
      have hl : t (r l) ∈ (univ : Finset (Fin 4)).image (t ∘ r) :=
        Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
      exact fromRel_of_ne_of_rel hxl.ne
        (Or.inl ⟨Finset.mem_union.mpr (Or.inl hx),
          Finset.mem_union.mpr (Or.inr hl), hxl, Or.inl hx⟩)
    · intro I J hmodel
      first
      | solve_by_elim [CertifiedWheelMinorFourColour.certified_wheel_minor_four_colour]
      | solve_by_elim [certified_wheel_minor_four_colour]
      | exact?
      | have hminor : C21.IsMinor J (host A (t ∘ r)) := by
          first | exact hmodel | exact?
        first
        | solve_by_elim [CertifiedWheelMinorFourColour.certified_wheel_minor_four_colour]
        | solve_by_elim [certified_wheel_minor_four_colour]
        | exact?
        | apply hcolour _ J
          let F : SimpleGraph.Hom (host A (t ∘ r)) (wheel A (t ∘ r)) :=
            ⟨some, fun {x y} h =>
              fromRel_of_ne_of_rel (fun e => h.ne (Option.some.inj e))
                (Or.inl ⟨x, y, rfl, rfl, h⟩)⟩
          have hF : Function.Injective F := fun _ _ e => Option.some.inj e
          have hhost : C21.IsMinor (host A (t ∘ r)) (wheel A (t ∘ r)) := by
            exact?
          have hJ : C21.IsMinor J (wheel A (t ∘ r)) := by
            first | exact hminor.trans hhost | exact?
          obtain ⟨hp₅, hp₃₃⟩ := hp
          constructor
          · intro h
            apply hp₅
            first | exact h.trans hJ | exact?
          · intro h
            apply hp₃₃
            first | exact h.trans hJ | exact?
  · intro a b c d i j x y hn hm hbad hsmall
    by_contra hother
    let r := failureOrder a b c d
    let s := failureOrder i j x y
    have hr : Function.Injective r := failureOrder_injective a b c d hn
    have hs : Function.Injective s := failureOrder_injective i j x y hm
    have hover :
        3 ≤ (((univ : Finset (Fin 4)).image (t ∘ r)) ∩
          ((univ : Finset (Fin 4)).image (t ∘ s))).card :=
      CriticalSixCertifiedFourRimOverlap.critical_six_certified_four_rim_overlap
        G A B (t ∘ r) (t ∘ s) hcrit hconn hsep hB hA hcard
        (ht.comp hr) (ht.comp hs) (hsub r) (hsub s) heuler
        (hcert a b c d hn hbad) (hcert i j x y hm hother)
    change 3 ≤ (((univ : Finset (Fin 4)).image (t ∘ failureOrder a b c d)) ∩
      ((univ : Finset (Fin 4)).image (t ∘ failureOrder i j x y))).card at hover
    rw [himage a b c d, himage i j x y, hinter, Finset.card_image_of_injective _ ht]
      at hover
    omega

end PaperFour.CriticalSixRootTableGoodFromCertifiedWheels

#print axioms PaperFour.CriticalSixRootTableGoodFromCertifiedWheels.critical_six_root_table_good_from_certified_wheels
