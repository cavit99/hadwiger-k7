import PaperFour.CutEquiv
import PaperFour.Cuts
import PaperFour.SingletonEquiv

namespace PaperFour.TwoCutComponentSides
open C21 C21.Graph Finset
open scoped Classical
private theorem reach_classes_separated
    (G : Graph) (S : Finset (Fin G.n)) {a b : Fin G.n}
    (hab : ¬ Within G.graph (fun z => z ∉ S) a b)
    (A B : Finset (Fin G.n))
    (hA : ∀ x, x ∈ A ↔ Within G.graph (fun z => z ∉ S) a x)
    (hB : ∀ x, x ∈ B ↔ Within G.graph (fun z => z ∉ S) b x) :
    G.Separated A B := by
  refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
  · intro x hxA hxB
    exact hab (((hA x).mp hxA).trans ((hB x).mp hxB).reverse)
  · intro x hx y hy hxy
    have py := (hB y).mp hy
    exact hab ((((hA x).mp hx).step hxy py.finish).trans py.reverse)

private theorem cut_card_lower_bound (G : Graph) (hK : KConnected 7 G)
    (S : Finset (Fin G.n)) (hS : PaperFour.Cut G S) : 7 ≤ S.card := by
  have lower : ∀ n : ℕ, ∀ U : Finset (Fin G.n),
      U.card = n → PaperFour.Cut G U → 7 ≤ U.card := by
    intro n
    refine Nat.strongRecOn n ?_
    intro m ih U hUm hU
    by_cases hsmall : ∃ V, V ⊂ U ∧ PaperFour.Cut G V
    · obtain ⟨V, hVU, hV⟩ := hsmall
      have hlt := Finset.card_lt_card hVU
      have hVm : V.card < m := by simpa only [hUm] using hlt
      exact le_trans (ih V.card hVm V rfl hV) (Nat.le_of_lt hlt)
    · have hmin : ∀ V ⊂ U, ¬ PaperFour.Cut G V := by
        intro V hVU hV
        exact hsmall ⟨V, hVU, hV⟩
      obtain ⟨a, ha, b, hb, hab⟩ := (PaperFour.CutEquiv.cut_equiv G U).mp hU
      obtain ⟨A, hA, hboundary⟩ := PaperFour.Cuts.full_boundary G U hU hmin a ha
      obtain ⟨B, hB, _⟩ := PaperFour.Cuts.full_boundary G U hU hmin b hb
      have haA : A.Nonempty := ⟨a, (hA a).mpr (.refl ha)⟩
      have hbB : B.Nonempty := ⟨b, (hB b).mpr (.refl hb)⟩
      have hbound := hK.2 A B haA hbB (reach_classes_separated G U hab A B hA hB)
      simpa only [hboundary] using hbound
  exact lower S.card S rfl hS

private theorem reach_class_connected (G : Graph) (S : Finset (Fin G.n))
    (a : Fin G.n) (A : Finset (Fin G.n))
    (hA : ∀ x, x ∈ A ↔ Within G.graph (fun z => z ∉ S) a x) :
    ∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y := by
  have restrict : ∀ {u v : Fin G.n},
      Within G.graph (fun z => z ∉ S) u v →
      Within G.graph (fun z => z ∉ S) a u →
      Within G.graph (fun z => z ∈ A) u v := by
    intro u v p
    induction p with
    | refl _ =>
        intro hp
        exact .refl ((hA _).mpr hp)
    | step q adj hz ih =>
        intro hp
        exact .step (ih hp) adj ((hA _).mpr (.step (hp.trans q) adj hz))
  intro x hx y hy
  have px := (hA x).mp hx
  exact restrict (px.reverse.trans ((hA y).mp hy)) px

theorem two_cut_component_sides : ∀ (G : Graph) (T : Finset (Fin G.n)), KConnected 7 G → T.card = 7 → PaperFour.Cut G T → (∀ v, G.neighbours v ≠ T) → (∀ a ∉ T, ∀ b ∉ T, ∀ c ∉ T, Within G.graph (fun z => z ∉ T) a b ∨ Within G.graph (fun z => z ∉ T) a c ∨ Within G.graph (fun z => z ∉ T) b c) → ∃ A B : Finset (Fin G.n), G.Separated A B ∧ 2 ≤ A.card ∧ 2 ≤ B.card ∧ (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) ∧ (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) ∧ (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) ∧ G.boundary A = T ∧ G.boundary B = T := by
  classical
  intro G T hK hcard hCut hno hthree
  have hmin : ∀ S ⊂ T, ¬ PaperFour.Cut G S := by
    intro S hST hS
    have hlo := cut_card_lower_bound G hK S hS
    have hlt : S.card < 7 := by
      simpa only [hcard] using Finset.card_lt_card hST
    exact (Nat.not_lt_of_ge hlo) hlt
  obtain ⟨a, ha, b, hb, hab⟩ := (PaperFour.CutEquiv.cut_equiv G T).mp hCut
  obtain ⟨A, hA, hboundaryA⟩ := PaperFour.Cuts.full_boundary G T hCut hmin a ha
  obtain ⟨B, hB, hboundaryB⟩ := PaperFour.Cuts.full_boundary G T hCut hmin b hb
  have hsize (v : Fin G.n) (hv : v ∉ T) (D : Finset (Fin G.n))
      (hD : ∀ x, x ∈ D ↔ Within G.graph (fun z => z ∉ T) v x) : 2 ≤ D.card := by
    have hvD : v ∈ D := (hD v).mpr (.refl hv)
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨v, hvD⟩
    have hne : D.card ≠ 1 := by
      intro hone
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hone
      have hvw : v = w := by simpa only [hw, Finset.mem_singleton] using hvD
      have hiso : ∀ x, Within G.graph (fun z => z ∉ T) v x → x = v := by
        intro x hx
        have hxw : x = w := by
          simpa only [hw, Finset.mem_singleton] using (hD x).mpr hx
        exact hxw.trans hvw.symm
      exact hno v (PaperFour.SingletonEquiv.singleton_reverse G T v hK hcard hCut hv hiso)
    omega
  refine ⟨A, B, reach_classes_separated G T hab A B hA hB,
    hsize a ha A hA, hsize b hb B hB, ?_,
    reach_class_connected G T a A hA, reach_class_connected G T b B hB,
    hboundaryA, hboundaryB⟩
  intro x
  constructor
  · intro hx
    exact ⟨fun hxA => ((hA x).mp hxA).finish hx, fun hxB => ((hB x).mp hxB).finish hx⟩
  · rintro ⟨hxA, hxB⟩
    by_contra hx
    rcases hthree a ha b hb x hx with pab | pax | pbx
    · exact hab pab
    · exact hxA ((hA x).mpr pax)
    · exact hxB ((hB x).mpr pbx)

end PaperFour.TwoCutComponentSides

#print axioms PaperFour.TwoCutComponentSides.two_cut_component_sides
