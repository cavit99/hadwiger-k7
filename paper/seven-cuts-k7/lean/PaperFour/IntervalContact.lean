import PaperFour

namespace PaperFour.IntervalContact
open C21 C21.Graph Finset
open scoped Classical
theorem within_first_portion {V : Type _} {G : SimpleGraph V}
    {K X Y : Finset V} {x y : V} (hdisj : Disjoint X Y)
    (p : Within G (fun z => z ∈ K) x y) :
    Within G (fun z => z ∈ K ∧ z ∉ X ∧ z ∉ Y) x y ∨
      ((∃ c, c ∈ X ∧ Within G (fun z => z ∈ K ∧ z ∉ Y) x c) ∨
        (∃ c, c ∈ Y ∧ Within G (fun z => z ∈ K ∧ z ∉ X) x c)) := by
  refine Within.recOn p
      (motive := fun t _ =>
        Within G (fun z => z ∈ K ∧ z ∉ X ∧ z ∉ Y) x t ∨
          ((∃ c, c ∈ X ∧ Within G (fun z => z ∈ K ∧ z ∉ Y) x c) ∨
            (∃ c, c ∈ Y ∧ Within G (fun z => z ∈ K ∧ z ∉ X) x c)))
      ?_ ?_
  · intro hK
    rcases Classical.em (x ∈ X) with hX | hX
    · rcases Classical.em (x ∈ Y) with hY | hY
      · exact (disjoint_left.mp hdisj hX hY).elim
      · exact Or.inr (Or.inl ⟨x, hX, Within.refl ⟨hK, hY⟩⟩)
    · rcases Classical.em (x ∈ Y) with hY | hY
      · exact Or.inr (Or.inr ⟨x, hY, Within.refl ⟨hK, hX⟩⟩)
      · exact Or.inl (Within.refl ⟨hK, hX, hY⟩)
  · intro _b c _q hadj hc ih
    rcases ih with havoid | ⟨d, hdX, hpath⟩ | ⟨d, hdY, hpath⟩
    · rcases Classical.em (c ∈ X) with hX | hX
      · rcases Classical.em (c ∈ Y) with hY | hY
        · exact (disjoint_left.mp hdisj hX hY).elim
        · exact Or.inr (Or.inl ⟨c, hX,
            Within.step (Within.mono (fun w hw => ⟨hw.1, hw.2.2⟩) havoid) hadj ⟨hc, hY⟩⟩)
      · rcases Classical.em (c ∈ Y) with hY | hY
        · exact Or.inr (Or.inr ⟨c, hY,
            Within.step (Within.mono (fun w hw => ⟨hw.1, hw.2.1⟩) havoid) hadj ⟨hc, hX⟩⟩)
        · exact Or.inl (Within.step havoid hadj ⟨hc, hX, hY⟩)
    · exact Or.inr (Or.inl ⟨d, hdX, hpath⟩)
    · exact Or.inr (Or.inr ⟨d, hdY, hpath⟩)
theorem concat_at_X {V : Type _} {G : SimpleGraph V}
    {K X Y : Finset V} {x y : V}
    (hdisj : Disjoint X Y) (hXK : X ⊆ K)
    (hX : ∀ a ∈ X, ∀ b ∈ X, Within G (fun z => z ∈ X) a b)
    (hx : ∃ c, c ∈ X ∧ Within G (fun z => z ∈ K ∧ z ∉ Y) x c)
    (hy : ∃ c, c ∈ X ∧ Within G (fun z => z ∈ K ∧ z ∉ Y) y c) :
    Within G (fun z => z ∈ K ∧ z ∉ Y) x y := by
  rcases hx with ⟨c, hc, px⟩
  rcases hy with ⟨d, hd, py⟩
  have hcd : Within G (fun z => z ∈ K ∧ z ∉ Y) c d :=
    Within.mono (fun v hv => ⟨hXK hv, disjoint_left.mp hdisj hv⟩) (hX c hc d hd)
  exact px.trans (hcd.trans py.reverse)

theorem concat_at_Y {V : Type _} {G : SimpleGraph V}
    {K X Y : Finset V} {x y : V}
    (hdisj : Disjoint X Y) (hYK : Y ⊆ K)
    (hY : ∀ a ∈ Y, ∀ b ∈ Y, Within G (fun z => z ∈ Y) a b)
    (hx : ∃ c, c ∈ Y ∧ Within G (fun z => z ∈ K ∧ z ∉ X) x c)
    (hy : ∃ c, c ∈ Y ∧ Within G (fun z => z ∈ K ∧ z ∉ X) y c) :
    Within G (fun z => z ∈ K ∧ z ∉ X) x y := by
  rcases hx with ⟨c, hc, px⟩
  rcases hy with ⟨d, hd, py⟩
  have hcd : Within G (fun z => z ∈ K ∧ z ∉ X) c d :=
    Within.mono (fun v hv => ⟨hYK hv, disjoint_right.mp hdisj hv⟩) (hY c hc d hd)
  exact px.trans (hcd.trans py.reverse)
theorem triple_contact_absurd {V : Type _} {G : SimpleGraph V}
    {K X Y : Finset V} {x : Fin 3 → V}
    (hdisj : Disjoint X Y) (hXK : X ⊆ K) (hYK : Y ⊆ K)
    (hK : ∀ a ∈ K, ∀ b ∈ K, Within G (fun z => z ∈ K) a b)
    (hX : ∀ a ∈ X, ∀ b ∈ X, Within G (fun z => z ∈ X) a b)
    (hY : ∀ a ∈ Y, ∀ b ∈ Y, Within G (fun z => z ∈ Y) a b)
    (hsepX : ∀ i j, i ≠ j → ¬ Within G (fun z => z ∈ K ∧ z ∉ X) (x i) (x j))
    (hsepY : ∀ i j, i ≠ j → ¬ Within G (fun z => z ∈ K ∧ z ∉ Y) (x i) (x j))
    (hxK : ∀ i, x i ∈ K) : False := by
  have hpath : ∀ i j, Within G (fun z => z ∈ K) (x i) (x j) :=
    fun i j => hK _ (hxK i) _ (hxK j)
  have n01 : (0 : Fin 3) ≠ 1 := by decide
  have n02 : (0 : Fin 3) ≠ 2 := by decide
  have n10 : (1 : Fin 3) ≠ 0 := by decide
  have n12 : (1 : Fin 3) ≠ 2 := by decide
  have n20 : (2 : Fin 3) ≠ 0 := by decide
  have hnotBoth : ∀ i j, i ≠ j →
      ¬ Within G (fun z => z ∈ K ∧ z ∉ X ∧ z ∉ Y) (x i) (x j) := by
    intro i j hij h
    exact hsepX i j hij (Within.mono (fun _ hz => ⟨hz.1, hz.2.1⟩) h)
  rcases within_first_portion hdisj (hpath 0 1) with hboth | hX0 | hY0
  · exact hnotBoth 0 1 n01 hboth
  · have h1 : ∃ c, c ∈ Y ∧ Within G (fun z => z ∈ K ∧ z ∉ X) (x 1) c := by
      rcases within_first_portion hdisj (hpath 1 0) with hboth | hX1 | hY1
      · exact (hnotBoth 1 0 n10 hboth).elim
      · exact (hsepY 0 1 n01 (concat_at_X hdisj hXK hX hX0 hX1)).elim
      · exact hY1
    have h2 : ∃ c, c ∈ Y ∧ Within G (fun z => z ∈ K ∧ z ∉ X) (x 2) c := by
      rcases within_first_portion hdisj (hpath 2 0) with hboth | hX2 | hY2
      · exact (hnotBoth 2 0 n20 hboth).elim
      · exact (hsepY 0 2 n02 (concat_at_X hdisj hXK hX hX0 hX2)).elim
      · exact hY2
    exact hsepX 1 2 n12 (concat_at_Y hdisj hYK hY h1 h2)
  · have h1 : ∃ c, c ∈ X ∧ Within G (fun z => z ∈ K ∧ z ∉ Y) (x 1) c := by
      rcases within_first_portion hdisj (hpath 1 0) with hboth | hX1 | hY1
      · exact (hnotBoth 1 0 n10 hboth).elim
      · exact hX1
      · exact (hsepX 0 1 n01 (concat_at_Y hdisj hYK hY hY0 hY1)).elim
    have h2 : ∃ c, c ∈ X ∧ Within G (fun z => z ∈ K ∧ z ∉ Y) (x 2) c := by
      rcases within_first_portion hdisj (hpath 2 0) with hboth | hX2 | hY2
      · exact (hnotBoth 2 0 n20 hboth).elim
      · exact hX2
      · exact (hsepX 0 2 n02 (concat_at_Y hdisj hYK hY hY0 hY2)).elim
    exact hsepY 1 2 n12 (concat_at_X hdisj hXK hX h1 h2)
theorem two_contacts : ∀ (G : Graph) (K X Y : Finset (Fin G.n)) (S : Fin 3 → Finset (Fin G.n)),
    Disjoint X Y → (∀ x ∈ K, ∀ y ∈ K, Within G.graph (fun z => z ∈ K) x y) →
    (∀ D ∈ [X,Y], ∀ x ∈ D, ∀ y ∈ D, Within G.graph (fun z => z ∈ D) x y) →
    (∀ D ∈ [X,Y], ∀ i j, i ≠ j → ∀ x ∈ K, ∀ y ∈ K,
      (∃ a ∈ S i, G.graph.Adj a x) → (∃ b ∈ S j, G.graph.Adj b y) →
      ¬ Within G.graph (fun z => z ∈ K ∧ z ∉ D) x y) →
    X ⊆ K → Y ⊆ K →
    ∃ i, ∀ x ∈ K, ∀ a ∈ S i, ¬ G.graph.Adj a x := by
  intro G K X Y S hXY hK hPort hSep hXK hYK
  by_contra hAll
  have hTouch : ∀ i : Fin 3, ∃ v, v ∈ K ∧ ∃ a, a ∈ S i ∧ G.graph.Adj a v := by
    intro i
    by_contra hnone
    apply hAll
    refine ⟨i, ?_⟩
    intro v hv a ha hadj
    exact hnone ⟨v, ⟨hv, ⟨a, ⟨ha, hadj⟩⟩⟩⟩
  let v : Fin 3 → Fin G.n := fun i => Classical.choose (hTouch i)
  have hv : ∀ i, v i ∈ K ∧ ∃ a, a ∈ S i ∧ G.graph.Adj a (v i) :=
    fun i => Classical.choose_spec (hTouch i)
  have hXin : X ∈ [X, Y] := List.mem_cons.2 (Or.inl rfl)
  have hYin : Y ∈ [X, Y] := List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))
  exact triple_contact_absurd (G := G.graph) hXY hXK hYK hK
    (fun a ha b hb => hPort X hXin a ha b hb)
    (fun a ha b hb => hPort Y hYin a ha b hb)
    (fun i j hij => hSep X hXin i j hij (v i) (hv i).1 (v j) (hv j).1 (hv i).2 (hv j).2)
    (fun i j hij => hSep Y hYin i j hij (v i) (hv i).1 (v j) (hv j).1 (hv i).2 (hv j).2)
    (fun i => (hv i).1)

end PaperFour.IntervalContact

#print axioms PaperFour.IntervalContact.two_contacts
