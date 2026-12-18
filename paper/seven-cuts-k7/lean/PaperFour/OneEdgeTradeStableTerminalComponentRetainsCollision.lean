import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.TripleDominate
import PaperFour.ReachBlock

namespace PaperFour.OneEdgeTradeStableTerminalComponentRetainsCollision
open C21 C21.Graph Finset
open scoped Classical
theorem one_edge_trade_stable_terminal_component_retains_collision : ∀ (G : Graph) (T A B U : Finset (Fin G.n)) (p q z t : Fin G.n) (g : Fin G.n → Fin 6), let D := A ∪ T; let W : Finset (Fin G.n) := {p,q,z,t}; let link := fun (a : Fin G.n) => Within G.graph (fun w => w ∈ D ∧ (g w = 1 ∨ g w = 3)) t a; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → [p,q,z,t].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → (∀ a ∈ W, ∀ b ∈ W, G.graph.Adj a b → ({a,b} : Finset (Fin G.n)) = {p,z}) → (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b) → (∀ u ∈ U, g u = 0) → g p = 1 → g q = 1 → g z = 2 → g t = 3 → (∀ u ∈ U, ∀ v ∈ U, Within G.graph (fun w => w ∈ D ∧ (g w = 0 ∨ g w = 4 ∨ g w = 5)) u v) → ∃ b : Fin G.n → Fin 6, (∀ a ∈ B ∪ T, ∀ c ∈ B ∪ T, G.graph.Adj a c → b a ≠ b c) ∧ (∀ u ∈ U, ∀ v ∈ T, b u = b v ↔ v ∈ U) ∧ (∀ a ∈ W, link a → b a = b t) := by
  intro G T A B U p q z t g D W link hcrit hsep hT hA _ hTU _ hcard hα
    hedge hg hgU hgp hgq hgz hgt hpaths
  have hUT : U ⊆ T := by
    intro x hx
    rw [hTU]
    exact Finset.mem_union.mpr (Or.inl hx)
  have hWT : W ⊆ T := by
    intro x hx
    rw [hTU]
    exact Finset.mem_union.mpr (Or.inr hx)
  have hTD : T ⊆ D := fun _ hx => Finset.mem_union.mpr (Or.inr hx)
  have htW : t ∈ W := by simp [W]
  have htT : t ∈ T := hWT htW
  have hUpos : 0 < U.card := by rw [hcard] <;> decide
  obtain ⟨s, hsU⟩ := Finset.card_pos.mp hUpos
  have hsT : s ∈ T := hUT hsU
  let P : Fin G.n → Prop := fun w => w ∈ D ∧ (g w = 0 ∨ g w = 4 ∨ g w = 5)
  let Q : Fin G.n → Prop := fun w => w ∈ D ∧ (g w = 1 ∨ g w = 3)
  have hsP : P s := ⟨hTD hsT, Or.inl (hgU s hsU)⟩
  have htQ : Q t := ⟨hTD htT, Or.inr hgt⟩
  obtain ⟨C, hsC, hC, hCP, _, _⟩ := PaperFour.ReachBlock.reach_block G P s hsP
  obtain ⟨L, htL, hL, hLQ, _, _⟩ := PaperFour.ReachBlock.reach_block G Q t htQ
  have hUC : ∀ x ∈ U, x ∈ C := fun x hx => (hC x).mpr (hpaths s hsU x hx)
  have hpalette (c : Fin 6) (hc : c = 0 ∨ c = 4 ∨ c = 5)
      (hd : c = 1 ∨ c = 2 ∨ c = 3) : False := by
    rcases hd with hd | hd | hd
    · rw [hd] at hc
      have hn : ¬ ((1 : Fin 6) = 0 ∨ (1 : Fin 6) = 4 ∨ (1 : Fin 6) = 5) := by decide
      exact hn hc
    · rw [hd] at hc
      have hn : ¬ ((2 : Fin 6) = 0 ∨ (2 : Fin 6) = 4 ∨ (2 : Fin 6) = 5) := by decide
      exact hn hc
    · rw [hd] at hc
      have hn : ¬ ((3 : Fin 6) = 0 ∨ (3 : Fin 6) = 4 ∨ (3 : Fin 6) = 5) := by decide
      exact hn hc
  have hCL (x : Fin G.n) (hx : x ∈ C) (hy : x ∈ L) : False :=
    hpalette (g x) (hCP x hx).2 ((hLQ x hy).2.imp_right Or.inr)
  have hCW (x : Fin G.n) (hx : x ∈ W) : x ∉ C := by
    intro hxC
    have hxcol : g x = 1 ∨ g x = 2 ∨ g x = 3 := by
      have he : x = p ∨ x = q ∨ x = z ∨ x = t := by simpa [W] using hx
      rcases he with he | he | he | he
      · exact Or.inl ((congrArg g he).trans hgp)
      · exact Or.inl ((congrArg g he).trans hgq)
      · exact Or.inr (Or.inl ((congrArg g he).trans hgz))
      · exact Or.inr (Or.inr ((congrArg g he).trans hgt))
    exact hpalette (g x) (hCP x hxC).2 hxcol
  have hCT (x : Fin G.n) (hxC : x ∈ C) (hxT : x ∈ T) : x ∈ U := by
    rw [hTU] at hxT
    rcases Finset.mem_union.mp hxT with hxU | hxW
    · exact hxU
    · exact (hCW x hxW hxC).elim
  have hLT (x : Fin G.n) (hxL : x ∈ L) (hxT : x ∈ T) : x ∈ W := by
    rw [hTU] at hxT
    rcases Finset.mem_union.mp hxT with hxU | hxW
    · exact (hCL x (hUC x hxU) hxL).elim
    · exact hxW
  have hzL : z ∉ L := by
    intro hz
    have hc := (hLQ z hz).2
    rw [hgz] at hc
    have hn : ¬ ((2 : Fin 6) = 1 ∨ (2 : Fin 6) = 3) := by decide
    exact hn hc
  have indep (S : Finset (Fin G.n))
      (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ G.graph.Adj a b) :
      G.graph.IsIndepSet (↑S : Set (Fin G.n)) := by
    intro a ha b hb hne
    first
    | exact hS a ha b hb
    | exact ⟨hne, hS a ha b hb⟩
    | exact ⟨hS a ha b hb, hne⟩
  have hnoU (a : Fin G.n) (ha : a ∈ U) (b : Fin G.n) (hb : b ∈ U) :
      ¬ G.graph.Adj a b := by
    intro e
    exact hg a (hTD (hUT ha)) b (hTD (hUT hb)) e
      ((hgU a ha).trans (hgU b hb).symm)
  have hUI := indep U hnoU
  have hCI : G.graph.IsIndepSet (↑(C ∩ T) : Set (Fin G.n)) := by
    apply indep
    intro a ha b hb
    obtain ⟨haC, haT⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbC, hbT⟩ := Finset.mem_inter.mp hb
    exact hnoU a (hCT a haC haT) b (hCT b hbC hbT)
  have hLI : G.graph.IsIndepSet (↑(L ∩ T) : Set (Fin G.n)) := by
    apply indep
    intro a ha b hb e
    obtain ⟨haL, haT⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbL, hbT⟩ := Finset.mem_inter.mp hb
    have he := hedge a (hLT a haL haT) b (hLT b hbL hbT) e
    have hz : z ∈ ({a,b} : Finset (Fin G.n)) := by rw [he]; simp
    rcases (show z = a ∨ z = b by simpa using hz) with heq | heq
    · exact hzL (heq.symm ▸ haL)
    · exact hzL (heq.symm ▸ hbL)
  have lift {F : Fin G.n → Prop} {a x : Fin G.n} (h : Within G.graph F a x) :
      Within G.graph (fun w => Within G.graph F a w) a x := by
    induction h with
    | refl ha => exact .refl (.refl ha)
    | step q e hz ih => exact .step ih e (.step q e hz)
  have connectedBlock (F : Fin G.n → Prop) (a : Fin G.n) (S : Finset (Fin G.n))
      (hS : ∀ x, x ∈ S ↔ Within G.graph F a x) :
      ∀ x ∈ S, ∀ y ∈ S, Within G.graph (fun w => w ∈ S) x y := by
    have fromRoot (x : Fin G.n) (hx : x ∈ S) :
        Within G.graph (fun w => w ∈ S) a x :=
      (lift ((hS x).mp hx)).mono (fun w hw => (hS w).mpr hw)
    intro x hx y hy
    exact (fromRoot x hx).reverse.trans (fromRoot y hy)
  have htNC : t ∉ C := hCW t htW
  have hst : s ≠ t := by
    intro he
    exact htNC (he ▸ hsC)
  let r : Fin G.n → Fin G.n := fun x => if x ∈ C then s else if x ∈ L then t else x
  let R := T.filter (fun x => r x = x)
  let M : Fin G.n → Finset (Fin G.n) := fun i => if i = s then C else if i = t then L else {i}
  have hrs : r s = s := by simp [r, hsC]
  have hrt : r t = t := by simp [r, htNC, htL]
  have hRF : ∀ i ∈ R, r i = i := fun _ hi => (Finset.mem_filter.mp hi).2
  have hRT : R ⊆ T := fun _ hi => (Finset.mem_filter.mp hi).1
  have howner : ∀ x ∈ T, r x ∈ R := by
    intro x hx
    by_cases hxC : x ∈ C
    · have he : r x = s := by simp [r, hxC]
      rw [he]
      exact Finset.mem_filter.mpr ⟨hsT, hrs⟩
    · by_cases hxL : x ∈ L
      · have he : r x = t := by simp [r, hxC, hxL]
        rw [he]
        exact Finset.mem_filter.mpr ⟨htT, hrt⟩
      · have he : r x = x := by simp [r, hxC, hxL]
        rw [he]
        exact Finset.mem_filter.mpr ⟨hx, he⟩
  have hrsC (x : Fin G.n) : r x = s ↔ x ∈ C := by
    by_cases hxC : x ∈ C
    · simp [r, hxC]
    · by_cases hxL : x ∈ L
      · simp [r, hxC, hxL, hst.symm]
      · have hxs : x ≠ s := fun he => hxC (he.symm ▸ hsC)
        simp [r, hxC, hxL, hxs]
  have hrtL (x : Fin G.n) : r x = t ↔ x ∈ L := by
    by_cases hxC : x ∈ C
    · have hxL : x ∉ L := hCL x hxC
      simp [r, hxC, hxL, hst]
    · by_cases hxL : x ∈ L
      · simp [r, hxC, hxL]
      · have hxt : x ≠ t := fun he => hxL (he.symm ▸ htL)
        simp [r, hxC, hxL, hxt]
  have hMs : M s = C := by simp [M]
  have hMt : M t = L := by simp [M, hst.symm]
  have hfiber (i : Fin G.n) (hi : i ∈ R) (x : Fin G.n) : x ∈ M i ↔ r x = i := by
    by_cases his : i = s
    · subst i
      rw [hMs]
      exact (hrsC x).symm
    · by_cases hit : i = t
      · subst i
        rw [hMt]
        exact (hrtL x).symm
      · have hMi : M i = {i} := by simp [M, his, hit]
        rw [hMi, Finset.mem_singleton]
        constructor
        · intro he
          rw [he]
          exact hRF i hi
        · intro he
          have hxC : x ∉ C := fun hx => his (he.symm.trans ((hrsC x).mpr hx))
          have hxL : x ∉ L := fun hx => hit (he.symm.trans ((hrtL x).mpr hx))
          simpa [r, hxC, hxL] using he
  have hmodels : ∀ i ∈ R,
      M i ⊆ D ∧
        (∀ x ∈ T, x ∈ M i ↔ r x = i) ∧
        (∀ x ∈ M i, ∀ y ∈ M i, Within G.graph (fun w => w ∈ M i) x y) ∧
        G.graph.IsIndepSet (↑(M i ∩ T) : Set (Fin G.n)) := by
    intro i hi
    refine ⟨?_, fun x _ => hfiber i hi x, ?_, ?_⟩
    all_goals
      by_cases his : i = s
      · subst i
        rw [hMs]
        first
        | exact fun x hx => (hCP x hx).1
        | exact connectedBlock P s C hC
        | exact hCI
      · by_cases hit : i = t
        · subst i
          rw [hMt]
          first
          | exact fun x hx => (hLQ x hx).1
          | exact connectedBlock Q t L hL
          | exact hLI
        · have hMi : M i = {i} := by simp [M, his, hit]
          have hiD : i ∈ D := hTD (hRT hi)
          rw [hMi]
          first
          | intro x hx
            rw [Finset.mem_singleton.mp hx]
            exact hiD
          | intro x hx y hy
            rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
            exact .refl (by simp)
          | apply indep
            intro x hx y hy e
            rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1,
              Finset.mem_singleton.mp (Finset.mem_inter.mp hy).1] at e
            exact hg i hiD i hiD e rfl
  have hdis : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (M i) (M j) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    exact hij (((hfiber i hi x).mp hxi).symm.trans ((hfiber j hj x).mp hxj))
  have hAB : Disjoint A B := hsep.1
  have hABT : Disjoint A (B ∪ T) := by
    apply Finset.disjoint_left.mpr
    intro x hxA hx
    rcases Finset.mem_union.mp hx with hxB | hxT
    · exact Finset.disjoint_left.mp hAB hxA hxB
    · exact ((hT x).mp hxT).1 hxA
  have hBT : Disjoint B T := by
    apply Finset.disjoint_left.mpr
    intro x hxB hxT
    exact ((hT x).mp hxT).2 hxB
  obtain ⟨b, hb, hsame, hdiff⟩ :=
    PaperFour.RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G A B T R r M hcrit hABT hBT hA hRT howner hRF hmodels hdis
  refine ⟨b, hb, ?_, ?_⟩
  · intro u hu v hv
    have huT : u ∈ T := hUT hu
    have hru : r u = s := (hrsC u).mpr (hUC u hu)
    constructor
    · intro he
      by_contra hvU
      have hrv : r u ≠ r v := by
        intro hr
        exact hvU (hCT v ((hrsC v).mp (hr.symm.trans hru)) hv)
      obtain ⟨w, hw, hvw⟩ :=
        PaperFour.TripleDominate.triple_dominates G T hα U hUT hcard hUI v
          (Finset.mem_sdiff.mpr ⟨hv, hvU⟩)
      have hwM : w ∈ M (r u) :=
        (hfiber (r u) (howner u huT) w).mpr (((hrsC w).mpr (hUC w hw)).trans hru.symm)
      have hvM : v ∈ M (r v) := (hfiber (r v) (howner v hv) v).mpr rfl
      exact hdiff u huT v hv hrv ⟨w, hwM, v, hvM, hvw.symm⟩ he
    · intro hvU
      exact hsame u huT v hv (hru.trans ((hrsC v).mpr (hUC v hvU)).symm)
  · intro a ha hal
    have haL : a ∈ L := (hL a).mpr hal
    exact hsame a (hWT ha) t htT (((hrtL a).mpr haL).trans hrt.symm)

end PaperFour.OneEdgeTradeStableTerminalComponentRetainsCollision

#print axioms PaperFour.OneEdgeTradeStableTerminalComponentRetainsCollision.one_edge_trade_stable_terminal_component_retains_collision
