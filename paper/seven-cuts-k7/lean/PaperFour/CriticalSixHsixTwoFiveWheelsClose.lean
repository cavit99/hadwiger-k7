import PaperFour.Glue
import PaperFour.HsixOppositePairsObstruction

namespace PaperFour.CriticalSixHsixTwoFiveWheelsClose
open C21 C21.Graph Finset
open scoped Classical
theorem critical_six_hsix_two_five_wheels_close : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (p q : Fin G.n) (r : Fin 5 → Fin G.n), SevenColour.CriticalAt 6 G → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → p ≠ q → Function.Injective r → (∀ i, r i ≠ p ∧ r i ≠ q) → let S := (univ : Finset (Fin 5)).image r; T = insert p (insert q S) → (∀ i j, G.graph.Adj (r i) (r j) ↔ i + 1 = j ∨ j + 1 = i) → let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val); let planar := fun (X : Type) (H : SimpleGraph X) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) H ∧ ¬ C21.IsMinor K33 H; let cone := fun (X : Type) (H : SimpleGraph X) (D : Finset X) => SimpleGraph.fromRel (fun u v : Option X => (∃ x y, u = some x ∧ v = some y ∧ H.Adj x y) ∨ (u = none ∧ ∃ x ∈ D, v = some x)); let side := fun (U : Finset (Fin G.n)) => SimpleGraph.fromRel (fun x y : Fin G.n => (x ∈ U ∪ S ∧ y ∈ U ∪ S ∧ G.graph.Adj x y ∧ (x ∈ U ∨ y ∈ U)) ∨ ∃ i : Fin 5, x = r i ∧ y = r (i + 1)); (∀ (X : Type) [Fintype X] (U V : Finset X) (t : Fin 5 → X) (J K : SimpleGraph X), Function.Injective t → let D := (univ : Finset (Fin 5)).image t; Disjoint U V → Disjoint U D → Disjoint V D → (∀ x y, J.Adj x y → x ∈ U ∪ D ∧ y ∈ U ∪ D) → (∀ x y, K.Adj x y → x ∈ V ∪ D ∧ y ∈ V ∪ D) → (∀ i j, J.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → (∀ i j, K.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → planar (Option X) (cone X J D) → planar (Option X) (cone X K D) → planar X (J ⊔ K)) → (∀ (X : Type) [Fintype X] (H : SimpleGraph X), planar X H → ∃ f : X → Fin 4, ∀ x y, H.Adj x y → f x ≠ f y) → planar (Option (Fin G.n)) (cone (Fin G.n) (side A) S) → planar (Option (Fin G.n)) (cone (Fin G.n) (side B) S) → False := by
  classical
  intro G A B T p q r hcrit hAB hT hpq hr hrpq S hTS hcycle
  intro K33 planar cone side hglue hfour hplanA hplanB
  let R (U : Finset (Fin G.n)) (x y : Fin G.n) : Prop :=
    (x ∈ U ∪ S ∧ y ∈ U ∪ S ∧ G.graph.Adj x y ∧ (x ∈ U ∨ y ∈ U)) ∨
      ∃ i : Fin 5, x = r i ∧ y = r (i + 1)
  have hadj (U : Finset (Fin G.n)) (x y : Fin G.n) :
      (side U).Adj x y ↔ x ≠ y ∧ (R U x y ∨ R U y x) := by
    change (SimpleGraph.fromRel (R U)).Adj x y ↔ _
    first
    | rfl
    | simp only [SimpleGraph.fromRel] <;> tauto
  have hne {x y : Fin G.n} (e : G.graph.Adj x y) : x ≠ y := by
    first
    | exact e.ne
    | exact G.graph.ne_of_adj e
    | intro he
      rw [he] at e
      simpa using e
  have hs (i : Fin 5) : r i ∈ S :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hsout {x : Fin G.n} (hx : x ∈ S) : x ∉ A ∧ x ∉ B := by
    apply (hT x).mp
    rw [hTS]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have hdA : Disjoint A S := by
    apply Finset.disjoint_left.mpr
    intro x hx hsx
    exact (hsout hsx).1 hx
  have hdB : Disjoint B S := by
    apply Finset.disjoint_left.mpr
    intro x hx hsx
    exact (hsout hsx).2 hx
  have supportR (U : Finset (Fin G.n)) (x y : Fin G.n) (h : R U x y) :
      x ∈ U ∪ S ∧ y ∈ U ∪ S := by
    rcases h with h | ⟨i, hi, hj⟩
    · exact ⟨h.1, h.2.1⟩
    · rw [hi, hj]
      exact ⟨Finset.mem_union.mpr (Or.inr (hs i)),
        Finset.mem_union.mpr (Or.inr (hs (i + 1)))⟩
  have supportSide (U : Finset (Fin G.n)) (x y : Fin G.n) (h : (side U).Adj x y) :
      x ∈ U ∪ S ∧ y ∈ U ∪ S := by
    rcases ((hadj U x y).mp h).2 with hxy | hyx
    · exact supportR U x y hxy
    · exact ⟨(supportR U y x hyx).2, (supportR U y x hyx).1⟩
  have rimR (U : Finset (Fin G.n)) (hout : ∀ i, r i ∉ U) (i j : Fin 5)
      (h : R U (r i) (r j)) : i + 1 = j := by
    rcases h with h | ⟨k, hi, hj⟩
    · rcases h.2.2.2 with hi | hj
      · exact (hout i hi).elim
      · exact (hout j hj).elim
    · have hik : i = k := hr hi
      have hjk : j = k + 1 := hr hj
      rw [hik, hjk]
  have rimSide (U : Finset (Fin G.n)) (hout : ∀ i, r i ∉ U) (i j : Fin 5) :
      (side U).Adj (r i) (r j) ↔ i + 1 = j ∨ j + 1 = i := by
    constructor
    · intro h
      rcases ((hadj U (r i) (r j)).mp h).2 with hxy | hyx
      · exact Or.inl (rimR U hout i j hxy)
      · exact Or.inr (rimR U hout j i hyx)
    · intro h
      refine (hadj U (r i) (r j)).mpr ⟨hne ((hcycle i j).mpr h), ?_⟩
      rcases h with hij | hji
      · exact Or.inl (Or.inr ⟨i, rfl, congrArg r hij.symm⟩)
      · exact Or.inr (Or.inr ⟨j, rfl, congrArg r hji.symm⟩)
  have rimA := rimSide A (fun i => (hsout (hs i)).1)
  have rimB := rimSide B (fun i => (hsout (hs i)).2)
  have hSImage (d : DecidableEq (Fin G.n)) :
      @Finset.image (Fin 5) (Fin G.n) d r univ = S := by
    apply Finset.ext
    intro x
    simp only [S, Finset.mem_image]
  have hplan : planar (Fin G.n) (side A ⊔ side B) := by
    refine hglue (Fin G.n) A B r (side A) (side B) hr hAB.1
      ?_ ?_ ?_ ?_ rimA rimB ?_ ?_
    · simpa only [hSImage] using hdA
    · simpa only [hSImage] using hdB
    · simpa only [hSImage, Finset.mem_union] using supportSide A
    · simpa only [hSImage, Finset.mem_union] using supportSide B
    · simpa only [hSImage] using hplanA
    · simpa only [hSImage] using hplanB
  obtain ⟨f, hf⟩ := hfour (Fin G.n) (side A ⊔ side B) hplan
  have locate (x : Fin G.n) (hxp : x ≠ p) (hxq : x ≠ q) :
      x ∈ A ∨ x ∈ B ∨ x ∈ S := by
    by_cases ha : x ∈ A
    · exact Or.inl ha
    by_cases hb : x ∈ B
    · exact Or.inr (Or.inl hb)
    have ht := (hT x).mpr ⟨ha, hb⟩
    rw [hTS] at ht
    exact Or.inr (Or.inr (by simpa only [Finset.mem_insert, hxp, hxq, false_or] using ht))
  have sideEdge (U : Finset (Fin G.n)) {x y : Fin G.n}
      (hx : x ∈ U ∪ S) (hy : y ∈ U ∪ S) (e : G.graph.Adj x y)
      (hu : x ∈ U ∨ y ∈ U) : (side U).Adj x y :=
    (hadj U x y).mpr ⟨hne e, Or.inl (Or.inl ⟨hx, hy, e, hu⟩)⟩
  have cover (x y : Fin G.n) (hxp : x ≠ p) (hxq : x ≠ q)
      (hyp : y ≠ p) (hyq : y ≠ q) (e : G.graph.Adj x y) :
      (side A ⊔ side B).Adj x y := by
    have hu : (side A).Adj x y ∨ (side B).Adj x y := by
      rcases locate x hxp hxq with hx | hx | hx <;>
        rcases locate y hyp hyq with hy | hy | hy
      · exact Or.inl (sideEdge A (Finset.mem_union.mpr (Or.inl hx))
          (Finset.mem_union.mpr (Or.inl hy)) e (Or.inl hx))
      · exact (hAB.2 x hx y hy e).elim
      · exact Or.inl (sideEdge A (Finset.mem_union.mpr (Or.inl hx))
          (Finset.mem_union.mpr (Or.inr hy)) e (Or.inl hx))
      · exact (hAB.2 y hy x hx e.symm).elim
      · exact Or.inr (sideEdge B (Finset.mem_union.mpr (Or.inl hx))
          (Finset.mem_union.mpr (Or.inl hy)) e (Or.inl hx))
      · exact Or.inr (sideEdge B (Finset.mem_union.mpr (Or.inl hx))
          (Finset.mem_union.mpr (Or.inr hy)) e (Or.inl hx))
      · exact Or.inl (sideEdge A (Finset.mem_union.mpr (Or.inr hx))
          (Finset.mem_union.mpr (Or.inl hy)) e (Or.inr hy))
      · exact Or.inr (sideEdge B (Finset.mem_union.mpr (Or.inr hx))
          (Finset.mem_union.mpr (Or.inl hy)) e (Or.inr hy))
      · change x ∈ (univ : Finset (Fin 5)).image r at hx
        change y ∈ (univ : Finset (Fin 5)).image r at hy
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
        rw [← hi, ← hj] at e ⊢
        exact Or.inl ((rimA i j).mpr ((hcycle i j).mp e))
    first
    | exact hu
    | simpa only [SimpleGraph.sup_adj] using hu
  let lift4 (i : Fin 4) : Fin 6 :=
    ⟨i.val, Nat.lt_trans i.isLt (by decide : 4 < 6)⟩
  let c (x : Fin G.n) : Fin 6 :=
    if x = p then 4 else if x = q then 5 else lift4 (f x)
  have fresh4 (i : Fin 4) : (4 : Fin 6) ≠ lift4 i := by
    intro h
    have hv : 4 = i.val := congrArg Fin.val h
    exact (Nat.ne_of_lt i.isLt) hv.symm
  have fresh5 (i : Fin 4) : (5 : Fin 6) ≠ lift4 i := by
    intro h
    have hv : 5 = i.val := congrArg Fin.val h
    exact (Nat.ne_of_lt (Nat.lt_trans i.isLt (by decide : 4 < 5))) hv.symm
  have h45 : (4 : Fin 6) ≠ 5 := by decide
  have proper (x y : Fin G.n) (e : G.graph.Adj x y) : c x ≠ c y := by
    by_cases hxp : x = p
    · have hyp : y ≠ p := fun h => hne e (hxp.trans h.symm)
      by_cases hyq : y = q
      · simpa only [c, ite_eq_left hxp, ite_eq_right hyp, ite_eq_left hyq] using h45
      · simpa only [c, ite_eq_left hxp, ite_eq_right hyp, ite_eq_right hyq] using fresh4 (f y)
    · by_cases hyp : y = p
      · by_cases hxq : x = q
        · simpa only [c, ite_eq_right hxp, ite_eq_left hyp, ite_eq_left hxq] using Ne.symm h45
        · simpa only [c, ite_eq_right hxp, ite_eq_left hyp, ite_eq_right hxq]
            using Ne.symm (fresh4 (f x))
      · by_cases hxq : x = q
        · have hyq : y ≠ q := fun h => hne e (hxq.trans h.symm)
          simpa only [c, ite_eq_right hxp, ite_eq_right hyp, ite_eq_left hxq, ite_eq_right hyq]
            using fresh5 (f y)
        · by_cases hyq : y = q
          · simpa only [c, ite_eq_right hxp, ite_eq_right hyp, ite_eq_right hxq, ite_eq_left hyq]
              using Ne.symm (fresh5 (f x))
          · have hl : lift4 (f x) ≠ lift4 (f y) := by
              intro h
              have hv := congrArg (fun z : Fin 6 => z.val) h
              exact hf x y (cover x y hxp hxq hyp hyq e) (Fin.ext hv)
            simpa only [c, ite_eq_right hxp, ite_eq_right hyp, ite_eq_right hxq, ite_eq_right hyq]
              using hl
  have hcol : G.graph.Colorable 6 := by
    refine ⟨⟨c, ?_⟩⟩
    intro x y e
    exact proper x y e
  have hc := (C21.Graph.critical_iff_paper2 G).mp ((SevenColour.six_critical G).mp hcrit)
  first
  | exact hc.1 hcol
  | exact hc.2 hcol
  | cases hc <;> solve_by_elim

end PaperFour.CriticalSixHsixTwoFiveWheelsClose

#print axioms PaperFour.CriticalSixHsixTwoFiveWheelsClose.critical_six_hsix_two_five_wheels_close
