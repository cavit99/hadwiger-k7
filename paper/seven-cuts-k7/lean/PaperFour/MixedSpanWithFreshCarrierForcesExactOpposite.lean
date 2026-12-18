import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.TripleDominate

namespace PaperFour.MixedSpanWithFreshCarrierForcesExactOpposite
open C21 C21.Graph Finset
open scoped Classical
theorem mixed_span_with_fresh_carrier_forces_exact_opposite : ∀ (G : Graph) (T A B U : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let V := ({p,q,t} : Finset (Fin G.n)); let link := fun (i j : Fin 6) (a b : Fin G.n) => Within G.graph (fun w => w ∈ D ∧ (f w = i ∨ f w = j)) a b; SevenColour.CriticalAt 6 G → A.Nonempty → Disjoint A (B ∪ T) → Disjoint B T → [p,q,z,t].Nodup → T = U ∪ {p,q,z,t} → Disjoint U {p,q,z,t} → U.card = 3 → G.graph.IsIndepSet (↑V : Set (Fin G.n)) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → f a ≠ f b) → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 3 → (∀ u ∈ U, ∀ v ∈ U, Within G.graph (fun w => w ∈ D ∧ (f w = 0 ∨ f w = 4 ∨ f w = 5)) u v) → link 1 3 t p → link 1 3 t q → ∃ g : Fin G.n → Fin 6, (∀ a ∈ B ∪ T, ∀ b ∈ B ∪ T, G.graph.Adj a b → g a ≠ g b) ∧ ∀ a ∈ T, ∀ b ∈ T, g a = g b ↔ a = b ∨ (a ∈ U ∧ b ∈ U) ∨ (a ∈ V ∧ b ∈ V) := by
  intro G T A B U p q z t f D V link hc ha hAB hBT hn hT hdis hUcard
    hVi hα hf h0 hp hq hz ht hspan htp htq
  classical
  have hpart (x : Fin G.n) : x ∈ T ↔ x ∈ U ∨ x ∈ V ∨ x = z := by
    simp [hT, V, or_assoc, or_left_comm, or_comm]
  have hUT : U ⊆ T := by
    intro x hx
    exact (hpart x).2 (Or.inl hx)
  have hVT : V ⊆ T := by
    intro x hx
    exact (hpart x).2 (Or.inr (Or.inl hx))
  have hzT : z ∈ T := (hpart z).2 (Or.inr (Or.inr rfl))
  have hpV : p ∈ V := by simp [V]
  have htV : t ∈ V := by simp [V]
  have hVcol (x : Fin G.n) (hx : x ∈ V) : f x = 1 ∨ f x = 3 := by
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with e | e | e
    · rw [e]
      exact Or.inl hp
    · rw [e]
      exact Or.inl hq
    · rw [e]
      exact Or.inr ht
  have hzV : z ∉ V := by
    intro hx
    simpa [hz] using hVcol z hx
  have hzU : z ∉ U := by
    intro hx
    exact (Finset.disjoint_left.mp hdis) hx (by simp)
  have hUV (x : Fin G.n) (hx : x ∈ U) : x ∉ V := by
    intro hy
    apply (Finset.disjoint_left.mp hdis) hx
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with e | e | e <;> simp [e]
  have hpq : p ≠ q := by
    intro e
    exact (List.nodup_cons.mp hn).1 (by simp [e])
  have hpt : p ≠ t := by
    intro e
    simpa [hp, ht] using congrArg f e
  have hqt : q ≠ t := by
    intro e
    simpa [hq, ht] using congrArg f e
  have hVcard : V.card = 3 := by
    have h₁ : p ∉ ({q,t} : Finset (Fin G.n)) := by simp [hpq, hpt]
    have h₂ : q ∉ ({t} : Finset (Fin G.n)) := by simpa using hqt
    change (insert p (insert q ({t} : Finset (Fin G.n)))).card = 3
    rw [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂] <;> simp
  have hUi : G.graph.IsIndepSet (↑U : Set (Fin G.n)) := by
    intro x hx y hy _ e
    have hxU : x ∈ U := hx
    have hyU : y ∈ U := hy
    exact hf x (Finset.mem_union.mpr (Or.inr (hUT hxU)))
      y (Finset.mem_union.mpr (Or.inr (hUT hyU))) e
      ((h0 x hxU).trans (h0 y hyU).symm)
  obtain ⟨u, hu⟩ : U.Nonempty := Finset.card_pos.mp (by rw [hUcard]; decide)
  have hup : u ≠ p := fun e => hUV p (e ▸ hu) hpV
  have huz : u ≠ z := fun e => hzU (e ▸ hu)
  have hpz : p ≠ z := fun e => hzV (e ▸ hpV)
  let fresh : Fin G.n → Prop := fun x => f x = 0 ∨ f x = 4 ∨ f x = 5
  let mixed : Fin G.n → Prop := fun x => f x = 1 ∨ f x = 3
  let carrier (P : Fin G.n → Prop) (a : Fin G.n) : Finset (Fin G.n) :=
    Finset.univ.filter (fun x => Within G.graph (fun w => w ∈ D ∧ P w) a x)
  have hcar (P : Fin G.n → Prop) (a x : Fin G.n) :
      x ∈ carrier P a ↔ Within G.graph (fun w => w ∈ D ∧ P w) a x := by
    simp [carrier]
  have hlift (P : Fin G.n → Prop) (a x : Fin G.n)
      (h : Within G.graph (fun w => w ∈ D ∧ P w) a x) :
      Within G.graph (fun w => w ∈ carrier P a) a x := by
    induction h with
    | refl hx => exact .refl ((hcar P a a).2 (.refl hx))
    | step path e hy ih => exact .step ih e ((hcar P a _).2 (.step path e hy))
  have hconn (P : Fin G.n → Prop) (a : Fin G.n) :
      ∀ x ∈ carrier P a, ∀ y ∈ carrier P a,
        Within G.graph (fun w => w ∈ carrier P a) x y := by
    intro x hx y hy
    exact (hlift P a x ((hcar P a x).1 hx)).reverse.trans
      (hlift P a y ((hcar P a y).1 hy))
  let F := carrier fresh u
  let C := carrier mixed t
  have hFend (x : Fin G.n) (hx : x ∈ F) : x ∈ D ∧ fresh x :=
    ((hcar fresh u x).1 hx).finish
  have hCend (x : Fin G.n) (hx : x ∈ C) : x ∈ D ∧ mixed x :=
    ((hcar mixed t x).1 hx).finish
  have hFterm (x : Fin G.n) (hx : x ∈ T) : x ∈ F ↔ x ∈ U := by
    constructor
    · intro hxF
      have hcol := (hFend x hxF).2
      rcases (hpart x).1 hx with hxU | hxV | e
      · exact hxU
      · rcases hVcol x hxV with e | e <;> simp [fresh, e] at hcol
      · rw [e] at hcol
        simp [fresh, hz] at hcol
    · intro hxU
      exact (hcar fresh u x).2 (hspan u hu x hxU)
  have hCterm (x : Fin G.n) (hx : x ∈ T) : x ∈ C ↔ x ∈ V := by
    constructor
    · intro hxC
      have hcol := (hCend x hxC).2
      rcases (hpart x).1 hx with hxU | hxV | e
      · simp [mixed, h0 x hxU] at hcol
      · exact hxV
      · rw [e] at hcol
        simp [mixed, hz] at hcol
    · intro hxV
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hxV
      rcases hxV with e | e | e
      · rw [e]
        exact (hcar mixed t p).2 htp
      · rw [e]
        exact (hcar mixed t q).2 htq
      · rw [e]
        exact (hcar mixed t t).2
          (.refl ⟨Finset.mem_union.mpr (Or.inr (hVT htV)), Or.inr ht⟩)
  have hFT : F ∩ T = U := by
    ext x
    simp only [Finset.mem_inter]
    exact ⟨fun h => (hFterm x h.2).1 h.1,
      fun h => ⟨(hFterm x (hUT h)).2 h, hUT h⟩⟩
  have hCT : C ∩ T = V := by
    ext x
    simp only [Finset.mem_inter]
    exact ⟨fun h => (hCterm x h.2).1 h.1,
      fun h => ⟨(hCterm x (hVT h)).2 h, hVT h⟩⟩
  let Z : Finset (Fin G.n) := {z}
  have hZmem (x : Fin G.n) : x ∈ Z ↔ x = z := by simp [Z]
  have hFC : Disjoint F C := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hm : f x = 1 ∨ f x = 3 := (hCend x hy).2
    have hfr : f x = 0 ∨ f x = 4 ∨ f x = 5 := (hFend x hx).2
    rcases hfr with e | e | e <;> simpa [e] using hm
  have hFZ : Disjoint F Z := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rw [(hZmem x).1 hy] at hx
    exact hzU ((hFterm z hzT).1 hx)
  have hCZ : Disjoint C Z := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rw [(hZmem x).1 hy] at hx
    exact hzV ((hCterm z hzT).1 hx)
  let R : Finset (Fin G.n) := {u,p,z}
  let r (x : Fin G.n) := if x ∈ U then u else if x ∈ V then p else z
  let M (i : Fin G.n) := if i = u then F else if i = p then C else Z
  have hMu : M u = F := by simp [M]
  have hMp : M p = C := by simp [M, Ne.symm hup]
  have hMz : M z = Z := by simp [M, Ne.symm huz, Ne.symm hpz]
  have hru (x : Fin G.n) (hx : x ∈ U) : r x = u := by simp [r, hx]
  have hrp (x : Fin G.n) (hx : x ∈ V) : r x = p := by
    have hxU : x ∉ U := fun hy => hUV x hy hx
    simp [r, hx, hxU]
  have hrz : r z = z := by simp [r, hzU, hzV]
  have hclass (x : Fin G.n) (hx : x ∈ T) :
      (r x = u ↔ x ∈ U) ∧ (r x = p ↔ x ∈ V) ∧ (r x = z ↔ x = z) := by
    rcases (hpart x).1 hx with hxU | hxV | e
    · have hxz : x ≠ z := fun e => hzU (e ▸ hxU)
      simp [hru x hxU, hxU, hUV x hxU, hxz, hup, huz]
    · have hxU : x ∉ U := fun hy => hUV x hy hxV
      have hxz : x ≠ z := fun e => hzV (e ▸ hxV)
      simp [hrp x hxV, hxU, hxV, hxz, Ne.symm hup, hpz]
    · rw [e]
      simp [hrz, hzU, hzV, Ne.symm huz, Ne.symm hpz]
  have hRcases (i : Fin G.n) (hi : i ∈ R) : i = u ∨ i = p ∨ i = z := by
    simpa [R] using hi
  have hRT : R ⊆ T := by
    intro i hi
    rcases hRcases i hi with e | e | e
    · rw [e]
      exact hUT hu
    · rw [e]
      exact hVT hpV
    · rw [e]
      exact hzT
  have hrR : ∀ x ∈ T, r x ∈ R := by
    intro x hx
    rcases (hpart x).1 hx with hxU | hxV | e
    · simp [R, hru x hxU]
    · simp [R, hrp x hxV]
    · simp [R, e, hrz]
  have hrfix : ∀ i ∈ R, r i = i := by
    intro i hi
    rcases hRcases i hi with e | e | e
    · rw [e]
      exact hru u hu
    · rw [e]
      exact hrp p hpV
    · rw [e]
      exact hrz
  have hbags (i : Fin G.n) (hi : i ∈ R) :
      M i ⊆ A ∪ T ∧
        (∀ x ∈ T, x ∈ M i ↔ r x = i) ∧
        (∀ x ∈ M i, ∀ y ∈ M i, Within G.graph (fun w => w ∈ M i) x y) ∧
        G.graph.IsIndepSet (↑(M i ∩ T) : Set (Fin G.n)) := by
    rcases hRcases i hi with e | e | e
    · rw [e, hMu]
      refine ⟨?_, ?_, hconn fresh u, ?_⟩
      · intro x hx
        exact (hFend x hx).1
      · intro x hx
        exact (hFterm x hx).trans (hclass x hx).1.symm
      · rw [hFT]
        exact hUi
    · rw [e, hMp]
      refine ⟨?_, ?_, hconn mixed t, ?_⟩
      · intro x hx
        exact (hCend x hx).1
      · intro x hx
        exact (hCterm x hx).trans (hclass x hx).2.1.symm
      · rw [hCT]
        exact hVi
    · rw [e, hMz]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        rw [(hZmem x).1 hx]
        exact Finset.mem_union.mpr (Or.inr hzT)
      · intro x hx
        exact (hZmem x).trans (hclass x hx).2.2.symm
      · intro x hx y hy
        rw [(hZmem x).1 hx, (hZmem y).1 hy]
        exact .refl ((hZmem z).2 rfl)
      · intro x hx y hy hne
        have hx' : x ∈ Z ∩ T := hx
        have hy' : y ∈ Z ∩ T := hy
        exact (hne (((hZmem x).1 (Finset.mem_inter.mp hx').1).trans
          ((hZmem y).1 (Finset.mem_inter.mp hy').1).symm)).elim
  have hbagsDisj : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (M i) (M j) := by
    intro i hi j hj hij
    rcases hRcases i hi with ei | ei | ei <;>
      rcases hRcases j hj with ej | ej | ej <;> subst i <;> subst j
    all_goals
      first
      | exact (hij rfl).elim
      | simpa only [hMu, hMp, hMz] using hFC
      | simpa only [hMu, hMp, hMz] using hFC.symm
      | simpa only [hMu, hMp, hMz] using hFZ
      | simpa only [hMu, hMp, hMz] using hFZ.symm
      | simpa only [hMu, hMp, hMz] using hCZ
      | simpa only [hMu, hMp, hMz] using hCZ.symm
  obtain ⟨g, hg, hgeq, hgne⟩ :=
    PaperFour.RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G A B T R r M hc hAB hBT ha hRT hrR hrfix hbags hbagsDisj
  have hown (x : Fin G.n) (hx : x ∈ T) : x ∈ M (r x) :=
    ((hbags (r x) (hrR x hx)).2.1 x hx).2 rfl
  have hdom (x y : Fin G.n) (hx : x ∈ T) (hy : y ∈ T)
      (hne : r x ≠ r y) (hxz : r x ≠ z) :
      ∃ a ∈ M (r x), ∃ b ∈ M (r y), G.graph.Adj a b := by
    rcases (hpart x).1 hx with hxU | hxV | e
    · have hyU : y ∉ U := fun hyU => hne ((hru x hxU).trans (hru y hyU).symm)
      obtain ⟨a, haU, e⟩ := PaperFour.TripleDominate.triple_dominates
        G T hα U hUT hUcard hUi y (Finset.mem_sdiff.mpr ⟨hy, hyU⟩)
      refine ⟨a, ?_, y, hown y hy, e.symm⟩
      rw [hru x hxU, hMu]
      exact (hFterm a (hUT haU)).2 haU
    · have hyV : y ∉ V := fun hyV => hne ((hrp x hxV).trans (hrp y hyV).symm)
      obtain ⟨a, haV, e⟩ := PaperFour.TripleDominate.triple_dominates
        G T hα V hVT hVcard hVi y (Finset.mem_sdiff.mpr ⟨hy, hyV⟩)
      refine ⟨a, ?_, y, hown y hy, e.symm⟩
      rw [hrp x hxV, hMp]
      exact (hCterm a (hVT haV)).2 haV
    · exact (hxz (by simpa only [e] using hrz)).elim
  refine ⟨g, hg, ?_⟩
  intro a haT b hbT
  have heq : g a = g b ↔ r a = r b := by
    refine ⟨?_, hgeq a haT b hbT⟩
    intro e
    by_contra hne
    apply hgne a haT b hbT hne _ e
    by_cases haz : r a = z
    · have hbz : r b ≠ z := fun hz' => hne (haz.trans hz'.symm)
      have hba : r b ≠ r a := fun h => hne h.symm
      obtain ⟨x, hx, y, hy, hxy⟩ := hdom b a hbT haT hba hbz
      exact ⟨y, hy, x, hx, hxy.symm⟩
    · exact hdom a b haT hbT hne haz
  rw [heq]
  constructor
  · intro e
    rcases (hpart a).1 haT with haU | haV | haz
    · exact Or.inr (Or.inl ⟨haU, (hclass b hbT).1.1 (e.symm.trans (hru a haU))⟩)
    · exact Or.inr (Or.inr ⟨haV, (hclass b hbT).2.1.1 (e.symm.trans (hrp a haV))⟩)
    · have harz : r a = z := by simpa only [haz] using hrz
      have hbz := (hclass b hbT).2.2.1 (e.symm.trans harz)
      exact Or.inl (haz.trans hbz.symm)
  · rintro (e | ⟨haU, hbU⟩ | ⟨haV, hbV⟩)
    · exact congrArg r e
    · exact (hru a haU).trans (hru b hbU).symm
    · exact (hrp a haV).trans (hrp b hbV).symm

end PaperFour.MixedSpanWithFreshCarrierForcesExactOpposite

#print axioms PaperFour.MixedSpanWithFreshCarrierForcesExactOpposite.mixed_span_with_fresh_carrier_forces_exact_opposite
