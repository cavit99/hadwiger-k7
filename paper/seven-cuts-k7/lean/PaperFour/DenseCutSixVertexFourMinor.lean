import PaperFour.Ramsey
import PaperFour.BagModel

namespace PaperFour.DenseCutSixVertexFourMinor
open C21 C21.Graph Finset
open scoped Classical
private theorem sixFour_ne {G : Graph} {x y : Fin G.n} (h : G.graph.Adj x y) :
    x ≠ y := by
  intro e
  subst y
  simpa using h

private theorem sixFour_triple {V : Type*} [DecidableEq V] (A : Finset V)
    (hA : A.card = 3) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ A = {a, b, c} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have h₁ := Finset.card_erase_of_mem ha
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (A.erase a).card by omega)
  have h₂ := Finset.card_erase_of_mem hb
  obtain ⟨c, hc⟩ :=
    Finset.card_pos.mp (show 0 < ((A.erase a).erase b).card by omega)
  obtain ⟨hba, hbA⟩ := Finset.mem_erase.mp hb
  obtain ⟨hcb, hc'⟩ := Finset.mem_erase.mp hc
  obtain ⟨hca, hcA⟩ := Finset.mem_erase.mp hc'
  have hs : ({a, b, c} : Finset V) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  refine ⟨a, b, c, hba.symm, hca.symm, hcb.symm, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le hs
  simp [hA, hba.symm, hca.symm, hcb.symm]

open C21 renaming Within → PaperFour.Within in
private theorem sixFour_single {G : Graph} {a x y : Fin G.n}
    (hx : x ∈ ({a} : Finset (Fin G.n))) (hy : y ∈ ({a} : Finset (Fin G.n))) :
    PaperFour.Within G.graph (fun v => v ∈ ({a} : Finset (Fin G.n))) x y := by
  have e : x = y := (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
  rw [← e]
  first
  | exact .refl hx
  | exact .nil hx
  | constructor <;> assumption
private theorem sixFour_emit (G : Graph) (T A D : Finset (Fin G.n))
    (hAT : A ⊆ T) (hDT : D ⊆ T) (hA : A.card = 3)
    (hcl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.graph.Adj x y)
    (hD : D.Nonempty) (hDc : D.card ≤ 3) (hd : Disjoint A D)
    (hp : ∀ x ∈ D, ∀ y ∈ D, C21.Within G.graph (fun v => v ∈ D) x y)
    (hm : ∀ a ∈ A, ∃ d ∈ D, G.graph.Adj a d) :
    ∃ R ⊆ T, R.card ≤ 6 ∧
      ∃ M : C21.Model (⊤ : SimpleGraph (Fin 4)) G.graph, ∀ i x, M.bag i x → x ∈ R := by
  obtain ⟨a, b, c, hab, hac, hbc, hAe⟩ := sixFour_triple A hA
  have ha : a ∈ A := by simp [hAe]
  have hb : b ∈ A := by simp [hAe]
  have hc : c ∈ A := by simp [hAe]
  have haD : a ∉ D := Finset.disjoint_left.mp hd ha
  have hbD : b ∉ D := Finset.disjoint_left.mp hd hb
  have hcD : c ∉ D := Finset.disjoint_left.mp hd hc
  have eab := hcl a ha b hb hab
  have eac := hcl a ha c hc hac
  have ebc := hcl b hb c hc hbc
  have eba := eab.symm
  have eca := eac.symm
  have ecb := ebc.symm
  have back (v : Fin G.n) (hv : v ∈ A) : ∃ d ∈ D, G.graph.Adj d v := by
    obtain ⟨d, h, e⟩ := hm v hv
    exact ⟨d, h, e.symm⟩
  have ma := hm a ha
  have mb := hm b hb
  have mc := hm c hc
  have ra := back a ha
  have rb := back b hb
  have rc := back c hc
  let B : Fin 4 → Finset (Fin G.n) := ![{a}, {b}, {c}, D]
  have hn : ∀ i, (B i).Nonempty := by
    intro i
    fin_cases i <;> simp [B, hD]
  have hconn : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i,
      C21.Within G.graph (fun v => v ∈ B i) x y := by
    intro i x hx y hy
    fin_cases i
    · exact sixFour_single hx hy
    · exact sixFour_single hx hy
    · exact sixFour_single hx hy
    · exact hp x hx y hy
  have hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [B, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, haD, hbD, hcD] at hij ⊢
  have he : ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.graph.Adj x y := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [B] at hij ⊢ <;> assumption
  have hs : ∀ i, B i ⊆ A ∪ D := by
    intro i x hx
    fin_cases i <;> simp [B] at hx
    · exact Finset.mem_union.mpr (Or.inl (hx.symm ▸ ha))
    · exact Finset.mem_union.mpr (Or.inl (hx.symm ▸ hb))
    · exact Finset.mem_union.mpr (Or.inl (hx.symm ▸ hc))
    · exact Finset.mem_union.mpr (Or.inr hx)
  let M : C21.Model (⊤ : SimpleGraph (Fin 4)) G.graph := by
    refine ⟨fun i x => x ∈ B i, ?_, ?_, ?_, ?_⟩
    all_goals first
      | intro i x y hx hy
        exact hconn i x hx y hy
      | intro i x hx y hy
        exact hconn i x hx y hy
      | exact fun i => hn i
      | exact fun i j hij x hx hy => Finset.disjoint_left.mp (hdis i j hij) hx hy
      | exact fun i j x hij hx hy => Finset.disjoint_left.mp (hdis i j hij) hx hy
      | exact fun i j hij =>
          Set.disjoint_left.mpr (Finset.disjoint_left.mp (hdis i j hij))
      | intro i j x hx hy
        by_contra hij
        exact Finset.disjoint_left.mp (hdis i j hij) hx hy
      | intro i j hij
        have hij' : i ≠ j := by first | exact hij | simpa using hij
        exact he i j hij'
      | intro i j hij
        have hij' : i ≠ j := by first | exact hij | simpa using hij
        obtain ⟨x, hx, y, hy, e⟩ := he i j hij'
        first | exact ⟨x, y, hx, hy, e⟩ | exact ⟨x, y, e, hx, hy⟩
  refine ⟨A ∪ D, ?_, ?_, M, fun i x hx => hs i hx⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hAT hx
    · exact hDT hx
  · have h := Finset.card_union_le A D
    omega
private theorem sixFour_single_emit (G : Graph) (T A : Finset (Fin G.n)) (a : Fin G.n)
    (hAT : A ⊆ T) (ha : a ∈ T) (hA : A.card = 3) (haA : a ∉ A)
    (hcl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.graph.Adj x y)
    (hadj : ∀ x ∈ A, G.graph.Adj x a) :
    ∃ R ⊆ T, R.card ≤ 6 ∧
      ∃ M : C21.Model (⊤ : SimpleGraph (Fin 4)) G.graph, ∀ i x, M.bag i x → x ∈ R := by
  refine sixFour_emit G T A {a} hAT (by simpa) hA hcl (by simp) (by simp)
    (by simpa) (fun _ hx _ hy => sixFour_single hx hy) ?_
  exact fun x hx => ⟨a, by simp, hadj x hx⟩

private theorem sixFour_high (G : Graph) (T : Finset (Fin G.n)) (hT : T.card = 7)
    (hN : ∀ x ∈ T, 4 ≤ (T.filter (fun y => G.graph.Adj x y)).card)
    (htr : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z →
      G.graph.Adj x y ∨ G.graph.Adj x z ∨ G.graph.Adj y z) :
    ∃ R ⊆ T, R.card ≤ 6 ∧
      ∃ M : C21.Model (⊤ : SimpleGraph (Fin 4)) G.graph, ∀ i x, M.bag i x → x ∈ R := by
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  let S := T.erase d
  have hS : S.card = 6 := by simp [S, Finset.card_erase_of_mem hd, hT]
  have hST : S ⊆ T := fun _ hx => (Finset.mem_erase.mp hx).2
  let NS (x : Fin G.n) := S.filter (fun y => G.graph.Adj x y)
  have hNS (x) (hx : x ∈ S) : 3 ≤ (NS x).card := by
    let N := T.filter (fun y => G.graph.Adj x y)
    have hn : 4 ≤ N.card := hN x (hST hx)
    have he : NS x = N.erase d := by
      ext y
      simp only [NS, S, N, Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [he]
    by_cases hm : d ∈ N
    · rw [Finset.card_erase_of_mem hm]
      omega
    · rw [Finset.erase_eq_of_notMem hm]
      omega
  obtain ⟨A, hAS, hAc, hAcl⟩ := PaperFour.Ramsey.triangle_in_six G S hS
    (fun x hx y hy z hz => htr x (hST hx) y (hST hy) z (hST hz))
  let B := S \ A
  have hBS : B ⊆ S := fun _ hx => (Finset.mem_sdiff.mp hx).1
  have hBc : B.card = 3 := by
    simpa [B, Finset.card_sdiff_of_subset hAS, hS, hAc]
  have hdis : Disjoint A B :=
    Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)
  by_cases hi : ∃ b ∈ B, ∀ x ∈ B, ¬ G.graph.Adj b x
  · obtain ⟨b, hb, hiso⟩ := hi
    refine sixFour_single_emit G T A b (fun _ hx => hST (hAS hx))
      (hST (hBS hb)) hAc (Finset.mem_sdiff.mp hb).2 hAcl ?_
    intro a ha
    by_contra e
    have hsub : NS b ⊆ A.erase a := by
      intro x hx
      obtain ⟨hxS, ex⟩ := Finset.mem_filter.mp (show x ∈ S.filter _ from hx)
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro h
        exact e (by simpa only [h] using ex.symm)
      · by_contra hxA
        exact hiso x (Finset.mem_sdiff.mpr ⟨hxS, hxA⟩) ex
    have h₁ := Finset.card_le_card hsub
    have h₂ := hNS b (hBS hb)
    have h₃ := Finset.card_erase_of_mem ha
    omega
  · have hlink (x) (hx : x ∈ B) : ∃ z ∈ B, G.graph.Adj x z := by
      by_contra h
      exact hi ⟨x, hx, fun z hz e => h ⟨z, hz, e⟩⟩
    have hconn (x) (hx : x ∈ B) (y) (hy : y ∈ B) :
        C21.Within G.graph (fun v => v ∈ B) x y := by
      have p : C21.Within G.graph (fun v => v ∈ B) x x := by
        first | exact .refl hx | exact .nil hx | constructor <;> assumption
      by_cases hxy : x = y
      · rw [← hxy]
        exact p
      by_cases e : G.graph.Adj x y
      · exact .step p e hy
      obtain ⟨z, hz, ex⟩ := hlink x hx
      obtain ⟨t, ht, ey⟩ := hlink y hy
      let E := (B.erase x).erase y
      have hy' : y ∈ B.erase x := Finset.mem_erase.mpr ⟨fun h => hxy h.symm, hy⟩
      have hEc : E.card = 1 := by
        rw [show E = (B.erase x).erase y from rfl, Finset.card_erase_of_mem hy',
          Finset.card_erase_of_mem hx, hBc]
      have hzE : z ∈ E := Finset.mem_erase.mpr
        ⟨fun h => e (by simpa only [h] using ex),
          Finset.mem_erase.mpr ⟨(sixFour_ne ex).symm, hz⟩⟩
      have htE : t ∈ E := Finset.mem_erase.mpr
        ⟨(sixFour_ne ey).symm,
          Finset.mem_erase.mpr ⟨fun h => e (by simpa only [h] using ey.symm), ht⟩⟩
      have hzt : z = t := by
        by_contra h
        have hsub : ({z, t} : Finset (Fin G.n)) ⊆ E := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> assumption
        have hle := Finset.card_le_card hsub
        have hct : ({z, t} : Finset (Fin G.n)).card = 2 := by simp [h]
        omega
      exact .step (.step p ex hz) (by simpa only [hzt] using ey.symm) hy
    refine sixFour_emit G T A B (fun _ hx => hST (hAS hx))
      (fun _ hx => hST (hBS hx)) hAc hAcl
      (Finset.card_pos.mp (by omega)) (by omega) hdis hconn ?_
    intro a ha
    by_contra h
    have hsub : NS a ⊆ A.erase a := by
      intro x hx
      obtain ⟨hxS, ex⟩ := Finset.mem_filter.mp (show x ∈ S.filter _ from hx)
      refine Finset.mem_erase.mpr ⟨(sixFour_ne ex).symm, ?_⟩
      by_contra hxA
      exact h ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxA⟩, ex⟩
    have h₁ := Finset.card_le_card hsub
    have h₂ := hNS a (hAS ha)
    have h₃ := Finset.card_erase_of_mem ha
    omega
theorem dense_cut_six_vertex_four_minor : ∀ (G : Graph) (T : Finset (Fin G.n)), T.card = 7 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → ∃ R ⊆ T, R.card ≤ 6 ∧ ∃ M : C21.Model (⊤ : SimpleGraph (Fin 4)) G.graph, ∀ i x, M.bag i x → x ∈ R := by
  intro G T hT hI
  have htr : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z →
      G.graph.Adj x y ∨ G.graph.Adj x z ∨ G.graph.Adj y z := by
    intro x hx y hy z hz hxy hxz hyz
    by_contra e
    push_neg at e
    obtain ⟨exy, exz, eyz⟩ := e
    have eyx : ¬ G.graph.Adj y x := fun h => exy h.symm
    have ezx : ¬ G.graph.Adj z x := fun h => exz h.symm
    have ezy : ¬ G.graph.Adj z y := fun h => eyz h.symm
    let I : Finset (Fin G.n) := {x, y, z}
    have hIT : I ⊆ T := by
      intro v hv
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have hInd : G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
      intro u hu v hv huv
      change u ∈ I at hu
      change v ∈ I at hv
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;>
        subst u <;> subst v <;> first | contradiction | assumption
    have hc : I.card = 3 := by simp [I, hxy, hxz, hyz]
    have := hI I hIT hInd
    omega
  let N (v : Fin G.n) := T.filter (fun x => G.graph.Adj v x)
  by_cases hlo : ∃ w ∈ T, (N w).card ≤ 3
  · obtain ⟨w, hw, hwn⟩ := hlo
    let B := N w
    let A := T.erase w \ B
    have hBe : B ⊆ T.erase w := by
      intro b hb
      obtain ⟨hbT, e⟩ := Finset.mem_filter.mp (show b ∈ N w from hb)
      exact Finset.mem_erase.mpr ⟨(sixFour_ne e).symm, hbT⟩
    have hBT : B ⊆ T := fun _ hb => (Finset.mem_erase.mp (hBe hb)).2
    have hwB : w ∉ B := fun h => (Finset.mem_erase.mp (hBe h)).1 rfl
    have hAT : A ⊆ T := fun _ h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).2
    have hAc : A.card = 6 - B.card := by
      rw [show A = T.erase w \ B from rfl, Finset.card_sdiff_of_subset hBe,
        Finset.card_erase_of_mem hw, hT]
    have hAcl (x) (hx : x ∈ A) (y) (hy : y ∈ A) (hxy : x ≠ y) : G.graph.Adj x y := by
      obtain ⟨hxw, hxT⟩ := Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1
      obtain ⟨hyw, hyT⟩ := Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1
      have hnx : ¬ G.graph.Adj w x :=
        fun e => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxT, e⟩)
      have hny : ¬ G.graph.Adj w y :=
        fun e => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyT, e⟩)
      exact ((htr w hw x hxT y hyT (fun h => hxw h.symm) (fun h => hyw h.symm)
        hxy).resolve_left hnx).resolve_left hny
    have hBc : B.card ≤ 3 := hwn
    by_cases hlarge : 4 ≤ A.card
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
      have her := Finset.card_erase_of_mem ha
      have hthree : 3 ≤ (A.erase a).card := by omega
      obtain ⟨L, hL, hcL⟩ : ∃ L ⊆ A.erase a, L.card = 3 := by
        first | exact Finset.exists_subset_card_eq hthree | exact?
      have hLA : L ⊆ A := fun _ hx => (Finset.mem_erase.mp (hL hx)).2
      exact sixFour_single_emit G T L a (fun _ hx => hAT (hLA hx)) (hAT ha) hcL
        (fun h => (Finset.mem_erase.mp (hL h)).1 rfl)
        (fun x hx y hy hxy => hAcl x (hLA hx) y (hLA hy) hxy)
        (fun x hx => hAcl x (hLA hx) a ha (Finset.mem_erase.mp (hL hx)).1)
    · have hA3 : A.card = 3 := by omega
      have hB3 : B.card = 3 := by omega
      by_cases hpair : ∃ b ∈ B, ∃ c ∈ B, b ≠ c ∧
          ∀ a ∈ A, G.graph.Adj a b ∨ G.graph.Adj a c
      · obtain ⟨b, hb, c, hc, hbc, hcover⟩ := hpair
        let D : Finset (Fin G.n) := {w, b, c}
        have eb := (Finset.mem_filter.mp (show b ∈ N w from hb)).2
        have ec := (Finset.mem_filter.mp (show c ∈ N w from hc)).2
        have hwD : w ∈ D := by simp [D]
        have hbD : b ∈ D := by simp [D]
        have hcD : c ∈ D := by simp [D]
        have toRoot (x) (hx : x ∈ D) :
            C21.Within G.graph (fun v => v ∈ D) x w := by
          have p : C21.Within G.graph (fun v => v ∈ D) x x := by
            first | exact .refl hx | exact .nil hx | constructor <;> assumption
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact p
          · exact .step p eb.symm hwD
          · exact .step p ec.symm hwD
        have hconn (x) (hx : x ∈ D) (y) (hy : y ∈ D) :
            C21.Within G.graph (fun v => v ∈ D) x y := by
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact toRoot x hx
          · exact .step (toRoot x hx) eb hbD
          · exact .step (toRoot x hx) ec hcD
        refine sixFour_emit G T A D hAT ?_ hA3 hAcl ⟨w, hwD⟩ ?_ ?_ hconn ?_
        · intro x hx
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hw
          · exact hBT hb
          · exact hBT hc
        · simp [D, sixFour_ne eb, sixFour_ne ec, hbc]
        · apply Finset.disjoint_left.mpr
          intro x hx hy
          obtain ⟨hxe, hxB⟩ := Finset.mem_sdiff.mp hx
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact (Finset.mem_erase.mp hxe).1 rfl
          · exact hxB hb
          · exact hxB hc
        · intro a ha
          rcases hcover a ha with e | e
          · exact ⟨b, hbD, e⟩
          · exact ⟨c, hcD, e⟩
      · refine sixFour_single_emit G T B w hBT hw hB3 hwB ?_ ?_
        · intro b hb c hc hbc
          have hm : ∃ a ∈ A, ¬ G.graph.Adj a b ∧ ¬ G.graph.Adj a c := by
            by_contra h
            apply hpair
            refine ⟨b, hb, c, hc, hbc, ?_⟩
            intro a ha
            by_contra e
            push_neg at e
            exact h ⟨a, ha, e⟩
          obtain ⟨a, ha, eab, eac⟩ := hm
          have hab : a ≠ b := fun e => (Finset.mem_sdiff.mp ha).2 (e.symm ▸ hb)
          have hac : a ≠ c := fun e => (Finset.mem_sdiff.mp ha).2 (e.symm ▸ hc)
          exact ((htr a (hAT ha) b (hBT hb) c (hBT hc) hab hac hbc).resolve_left
            eab).resolve_left eac
        · intro b hb
          exact (Finset.mem_filter.mp (show b ∈ N w from hb)).2.symm
  · refine sixFour_high G T hT ?_ htr
    intro x hx
    change 4 ≤ (N x).card
    by_contra h
    exact hlo ⟨x, hx, by omega⟩

end PaperFour.DenseCutSixVertexFourMinor

#print axioms PaperFour.DenseCutSixVertexFourMinor.dense_cut_six_vertex_four_minor
