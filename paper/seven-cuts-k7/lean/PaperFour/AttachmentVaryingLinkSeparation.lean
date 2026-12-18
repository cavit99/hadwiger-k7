import PaperFour.FixedContract
import PaperFour.Glue
import PaperFour.TripleDominate
import PaperFour.IntervalSwap

namespace PaperFour.AttachmentVaryingLinkSeparation
open C21 C21.Graph Finset
open scoped Classical
theorem varying_link_repaint
    (G : Graph) (D M U : Finset (Fin G.n)) (y : Fin G.n)
    (f r : Fin G.n → Fin 6) :
    let C := fun u => (D \ insert y M).filter
      (fun w => Within G.graph (fun v => v ∈ D \ insert y M) u w)
    let S := fun u => (D.erase y).filter
      (fun w => Within G.graph (fun v => v ∈ D.erase y ∧ (f v = 0 ∨ f v = 2)) u w)
    U ⊆ D \ insert y M →
    U.card = 3 →
    (U.image C).card = 3 →
    (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → f a ≠ f b) →
    (∀ u ∈ U, f u = 0) →
    f y = 2 →
    (∀ w ∈ M, f w = 1 ∨ f w = 3 ∨ f w = 4) →
    (∀ u ∈ U, r u = 0 ∨ r u = 2 ∨ r u = 5) →
    (∀ u ∈ U, r u = 2 → ∀ w ∈ S u, ¬ G.graph.Adj w y) →
    ∃ d : Fin G.n → Fin 6,
      (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → d a ≠ d b) ∧
      (∀ u ∈ U, d u = r u) ∧
      ∀ w ∈ insert y M, d w = f w := by
  classical
  intro C S hU hcard himage hp hzero hy hM hr hmiss
  have hc : ∀ {u w}, w ∈ C u ↔ Within G.graph (fun v => v ∈ D \ insert y M) u w := by
    intro u w
    simp only [C, Finset.mem_filter]
    exact ⟨And.right, fun p => ⟨p.finish, p⟩⟩
  have hs : ∀ {u w}, w ∈ S u ↔
      Within G.graph (fun v => v ∈ D.erase y ∧ (f v = 0 ∨ f v = 2)) u w := by
    intro u w
    simp only [S, Finset.mem_filter]
    exact ⟨And.right, fun p => ⟨p.finish.1, p⟩⟩
  have hM02 : ∀ z ∈ M, ¬ (f z = 0 ∨ f z = 2) := by
    intro z hz
    rcases hM z hz with h | h | h <;> rw [h] <;> decide
  have hM05 : ∀ z ∈ M, f z ≠ 0 ∧ f z ≠ 5 := by
    intro z hz
    rcases hM z hz with h | h | h <;> rw [h] <;> decide
  have hsc : ∀ {u w}, w ∈ S u → w ∈ C u := by
    intro u w hw
    apply hc.mpr
    refine (hs.mp hw).mono ?_
    intro z hz
    obtain ⟨hzy, hzD⟩ := Finset.mem_erase.mp hz.1
    refine Finset.mem_sdiff.mpr ⟨hzD, ?_⟩
    intro hzQ
    rcases Finset.mem_insert.mp hzQ with he | hm
    · exact hzy he
    · exact hM02 z hm hz.2
  have hcInj : Set.InjOn C (↑U : Set (Fin G.n)) :=
    Finset.card_image_iff.mp (himage.trans hcard.symm)
  have hcEq : ∀ {u v w}, w ∈ C u → w ∈ C v → C u = C v := by
    intro u v w hu hv
    have p := (hc.mp hu).trans (hc.mp hv).reverse
    ext z
    exact ⟨fun hz => hc.mpr (p.reverse.trans (hc.mp hz)),
      fun hz => hc.mpr (p.trans (hc.mp hz))⟩
  let K := fun u w => (r u = 2 ∧ w ∈ S u) ∨ (r u = 5 ∧ w ∈ C u)
  have hkC : ∀ {u w}, K u w → w ∈ C u := by
    intro u w hw
    rcases hw with ⟨_, hw⟩ | ⟨_, hw⟩
    · exact hsc hw
    · exact hw
  have hcNext : ∀ {u a b}, a ∈ C u → b ∈ D \ insert y M →
      G.graph.Adj a b → b ∈ C u := by
    intro u a b ha hb e
    exact hc.mpr (.step (hc.mp ha) e hb)
  let d : Fin G.n → Fin 6 := fun w =>
    if h : ∃ u ∈ U, K u w then
      (Equiv.swap 0 (r (Classical.choose h))) (f w)
    else f w
  have hdOn : ∀ {u w}, u ∈ U → K u w → d w = (Equiv.swap 0 (r u)) (f w) := by
    intro u w hu hw
    have h : ∃ v ∈ U, K v w := ⟨u, hu, hw⟩
    have hv := Classical.choose_spec h
    have he : Classical.choose h = u :=
      hcInj hv.1 hu (hcEq (hkC hv.2) (hkC hw))
    dsimp only [d]
    rw [dif_pos h, he]
  have hdOff : ∀ {w}, (¬ ∃ u ∈ U, K u w) → d w = f w := by
    intro w hw
    exact dif_neg hw
  have havoid : ∀ {u a b}, u ∈ U → K u a → b ∈ D → G.graph.Adj a b →
      ¬ K u b → f b ≠ 0 ∧ f b ≠ r u := by
    intro u a b hu ha hb e hn
    rcases ha with ⟨h₂, ha⟩ | ⟨h₅, ha⟩
    · have hby : b ≠ y := by
        intro he
        exact hmiss u hu h₂ a ha (by simpa only [he] using e)
      have hbE := Finset.mem_erase.mpr ⟨hby, hb⟩
      have hnot : ¬ (f b = 0 ∨ f b = 2) := by
        intro hcol
        exact hn (Or.inl ⟨h₂, hs.mpr (.step (hs.mp ha) e ⟨hbE, hcol⟩)⟩)
      rw [h₂]
      exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
    · rw [h₅]
      by_cases hbQ : b ∈ insert y M
      · rcases Finset.mem_insert.mp hbQ with he | hm
        · rw [he, hy]
          decide
        · exact hM05 b hm
      · exact (hn (Or.inr ⟨h₅, hcNext ha (Finset.mem_sdiff.mpr ⟨hb, hbQ⟩) e⟩)).elim
  have hedge : ∀ {a b u}, a ∈ D → b ∈ D → G.graph.Adj a b →
      u ∈ U → K u a → d a ≠ d b := by
    intro a b u ha hb e hu hka
    by_cases hkb : K u b
    · rw [hdOn hu hka, hdOn hu hkb]
      exact fun h => hp a ha b hb e ((Equiv.swap 0 (r u)).injective h)
    · have hbNone : ¬ ∃ v ∈ U, K v b := by
        rintro ⟨v, hv, hkv⟩
        have hbv := hkC hkv
        have hbu := hcNext (hkC hka) (hc.mp hbv).finish e
        have he : u = v := hcInj hu hv (hcEq hbu hbv)
        exact hkb (by simpa only [he] using hkv)
      have hf := havoid hu hka hb e hkb
      have he : (Equiv.swap 0 (r u)) (f b) = f b :=
        Equiv.swap_apply_of_ne_of_ne hf.1 hf.2
      rw [hdOn hu hka, hdOff hbNone, ← he]
      exact fun h => hp a ha b hb e ((Equiv.swap 0 (r u)).injective h)
  refine ⟨d, ?_, ?_, ?_⟩
  · intro a ha b hb e
    by_cases hka : ∃ u ∈ U, K u a
    · obtain ⟨u, hu, hk⟩ := hka
      exact hedge ha hb e hu hk
    · by_cases hkb : ∃ u ∈ U, K u b
      · obtain ⟨u, hu, hk⟩ := hkb
        exact (hedge hb ha e.symm hu hk).symm
      · simpa only [hdOff hka, hdOff hkb] using hp a ha b hb e
  · intro u hu
    have hcu : u ∈ C u := hc.mpr (.refl (hU hu))
    rcases hr u hu with h₀ | h₂ | h₅
    · have hn : ¬ ∃ v ∈ U, K v u := by
        rintro ⟨v, hv, hkv⟩
        have he : v = u := hcInj hv hu (hcEq (hkC hkv) hcu)
        have hku : K u u := by simpa only [he] using hkv
        rcases hku with ⟨h, _⟩ | ⟨h, _⟩
        · exact (by decide : (0 : Fin 6) ≠ 2) (h₀.symm.trans h)
        · exact (by decide : (0 : Fin 6) ≠ 5) (h₀.symm.trans h)
      exact (hdOff hn).trans ((hzero u hu).trans h₀.symm)
    · obtain ⟨huD, huQ⟩ := Finset.mem_sdiff.mp (hU hu)
      have huy : u ≠ y := fun h => huQ (Finset.mem_insert.mpr (Or.inl h))
      have hsu : u ∈ S u :=
        hs.mpr (.refl ⟨Finset.mem_erase.mpr ⟨huy, huD⟩, Or.inl (hzero u hu)⟩)
      rw [hdOn hu (Or.inl ⟨h₂, hsu⟩), hzero u hu, Equiv.swap_apply_left]
    · rw [hdOn hu (Or.inr ⟨h₅, hcu⟩), hzero u hu, Equiv.swap_apply_left]
  · intro w hw
    apply hdOff
    rintro ⟨u, _, hkw⟩
    exact (Finset.mem_sdiff.mp (hc.mp (hkC hkw)).finish).2 hw
theorem varying_link_contract
    (G : Graph) (D B T W : Finset (Fin G.n)) (y : Fin G.n)
    (f : Fin G.n → Fin 6) :
    let R := D \ insert y W
    G.Critical →
    Disjoint D B →
    W ⊆ D →
    y ∈ T →
    y ∉ W →
    (∀ a ∈ W, ∀ b ∈ W, Within G.graph (fun w => w ∈ W) a b) →
    (∃ a ∈ W, ∃ b ∈ W, a ≠ b) →
    (∀ t ∈ T, t ∈ W → f t = 1) →
    (∀ t ∈ T, t ∈ R → f t = 0) →
    (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → f a ≠ f b) →
    ∃ g : Fin G.n → Fin 6,
      (∀ a ∈ B ∪ T, ∀ b ∈ B ∪ T, G.graph.Adj a b → g a ≠ g b) ∧
      (∀ a ∈ W, ∀ b ∈ W, g a = g b) ∧
      (∀ a b, Within G.graph (fun w => w ∈ R) a b → g a = g b) ∧
      ∀ w ∈ R, f w = 0 → G.graph.Adj w y → g w ≠ g y := by
  classical
  intro R hcrit hd hWD hyT hyW hconn htwo hTone hTzero hp
  obtain ⟨a, ha, b, hb, hab⟩ := htwo
  let L : Set (Fin G.n) := {w | w ∈ D ∧ w ≠ y}
  let Y : Set (Fin G.n) := {w | w ∈ B ∪ T ∨ w ∈ R ∧ f w = 0}
  have hWL : (↑W : Set (Fin G.n)) ⊆ L := by
    intro w hw
    exact ⟨hWD hw, fun he => hyW (he ▸ hw)⟩
  have hR : ∀ w, w ∈ L \ (↑W : Set (Fin G.n)) ↔ w ∈ R := by
    intro w
    change ((w ∈ D ∧ w ≠ y) ∧ w ∉ W) ↔ w ∈ D \ insert y W
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    tauto
  have hset :
      ({w | Within G.graph (fun v => v ∈ W) a w} : Set (Fin G.n)) ∪ ∅ = ↑W := by
    rw [Set.union_empty]
    ext w
    exact ⟨Within.finish, hconn a ha w⟩
  have hConnected : (SimpleGraph.induce (↑W : Set (Fin G.n)) G.graph).Connected := by
    rw [← hset]
    exact PaperFour.Bundle.within_union_attached_connected
      (B := fun v => v ∈ W) ha (U := (∅ : Set (Fin G.n))) (by
        intro u hu
        simp at hu)
  have hclass (J : Set (Fin G.n)) (i : Fin 6)
      (hJD : ∀ w ∈ J, w ∈ D) (hJi : ∀ w ∈ J, f w = i) :
      G.graph.IsIndepSet J := by
    intro s hs t ht _
    exact fun e => hp s (hJD s hs) t (hJD t ht) e ((hJi s hs).trans (hJi t ht).symm)
  have h₁ : G.graph.IsIndepSet (Y ∩ (↑W : Set (Fin G.n))) := by
    apply hclass _ 1
    · intro w hw
      exact hWD hw.2
    · intro w hw
      have hwY : w ∈ B ∪ T ∨ w ∈ R ∧ f w = 0 := hw.1
      rcases hwY with hwBT | ⟨hwR, _⟩
      · rcases Finset.mem_union.mp hwBT with hwB | hwT
        · exact (Finset.disjoint_left.mp hd (hWD hw.2) hwB).elim
        · exact hTone w hwT hw.2
      · exact ((Finset.mem_sdiff.mp hwR).2
          (Finset.mem_insert.mpr (Or.inr hw.2))).elim
  have h₂ : G.graph.IsIndepSet (Y ∩ (L \ (↑W : Set (Fin G.n)))) := by
    apply hclass _ 0
    · intro w hw
      exact (Finset.mem_sdiff.mp ((hR w).mp hw.2)).1
    · intro w hw
      have hwR := (hR w).mp hw.2
      have hwY : w ∈ B ∪ T ∨ w ∈ R ∧ f w = 0 := hw.1
      rcases hwY with hwBT | ⟨_, hf⟩
      · rcases Finset.mem_union.mp hwBT with hwB | hwT
        · exact (Finset.disjoint_left.mp hd (Finset.mem_sdiff.mp hwR).1 hwB).elim
        · exact hTzero w hwT hwR
      · exact hf
  obtain ⟨g, hbag, hres, _, hproper⟩ :=
    Paper2.ExtMader.sixColourable_after_component_contractions
      ((C21.Graph.critical_iff_paper2 G).mp hcrit) hWL hConnected
      (a := a) (b := b) ha hb hab h₁ h₂
  refine ⟨g, ?_, hbag, ?_, ?_⟩
  · intro s hs t ht e
    exact hproper s (Or.inl hs) t (Or.inl ht) e
  · intro s t p
    induction p with
    | refl => rfl
    | step q e hz ih =>
      exact ih.trans (hres _ ((hR _).mpr q.finish) _ ((hR _).mpr hz) e)
  · intro w hw hf e
    exact hproper w (Or.inr ⟨hw, hf⟩) y
      (Or.inl (Finset.mem_union.mpr (Or.inr hyT))) e
theorem varying_link_glue
    (G : Graph) (A B T U V M : Finset (Fin G.n))
    (x y u v : Fin G.n) (f g : Fin G.n → Fin 6) :
    let D := A ∪ T
    let C := fun a => (D \ insert y M).filter
      (fun w => Within G.graph (fun z => z ∈ D \ insert y M) a w)
    let S := fun a => (D.erase y).filter
      (fun w => Within G.graph (fun z => z ∈ D.erase y ∧ (f z = 0 ∨ f z = 2)) a w)
    G.Separated A B →
    (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) →
    T = U ∪ V ∪ {y} →
    U ⊆ D \ insert y M →
    V ⊆ M →
    U.card = 3 →
    V.card = 3 →
    (U.image C).card = 3 →
    x ∈ V →
    u ∈ U →
    v ∈ U →
    u ≠ v →
    g u = g v →
    (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) →
    (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → f a ≠ f b) →
    (∀ a ∈ U, f a = 0) →
    (∀ b ∈ V, f b = 1) →
    f y = 2 →
    (∀ w ∈ M, f w = 1 ∨ f w = 3 ∨ f w = 4) →
    (∀ a ∈ B ∪ T, ∀ b ∈ B ∪ T, G.graph.Adj a b → g a ≠ g b) →
    (∀ w ∈ V, g w = g x) →
    (∀ a ∈ U, g a = g y → ∀ w ∈ S a, ¬ G.graph.Adj w y) →
    G.graph.Colorable 6 := by
  classical
  intro D C S hsep ht hT hUD hVM hUcard hVcard hCcard hx hu hv huv heq
    hα hf hU hV hy hM hg hgV hmiss
  have hUT : U ⊆ T := by
    intro a ha
    rw [hT]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ha)))
  have hVT : V ⊆ T := by
    intro a ha
    rw [hT]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ha)))
  have hyT : y ∈ T := by
    rw [hT]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
  have hparts : ∀ a ∈ T, a ∈ U ∨ a ∈ V ∨ a = y := by
    intro a ha
    simp only [hT, Finset.mem_union, Finset.mem_singleton] at ha
    tauto
  have hiV : G.graph.IsIndepSet (↑V : Set (Fin G.n)) := by
    intro a ha b hb _
    exact fun e => hf a (Finset.mem_union.mpr (Or.inr (hVT ha)))
      b (Finset.mem_union.mpr (Or.inr (hVT hb))) e ((hV a ha).trans (hV b hb).symm)
  have haway : ∀ a ∈ T, f a ≠ 1 → g a ≠ g x := by
    intro a ha hfa
    have haV : a ∈ T \ V := Finset.mem_sdiff.mpr ⟨ha, fun h => hfa (hV a h)⟩
    obtain ⟨b, hb, e⟩ :=
      PaperFour.TripleDominate.triple_dominates G T hα V hVT hVcard hiV a haV
    intro he
    exact hg a (Finset.mem_union.mpr (Or.inr ha))
      b (Finset.mem_union.mpr (Or.inr (hVT hb))) e (he.trans (hgV b hb).symm)
  have hUx : ∀ a ∈ U, g a ≠ g x := by
    intro a ha
    apply haway a (hUT ha)
    rw [hU a ha]
    decide
  have hyx : g y ≠ g x := by
    apply haway y hyT
    rw [hy]
    decide
  have hcard : (U.image g).card ≤ 2 := by
    have hle : (U.image g).card ≤ U.card := Finset.card_image_le
    have hn : (U.image g).card ≠ U.card := by
      intro h
      exact huv ((Finset.card_image_iff.mp h) hu hv heq)
    omega
  have hlast : ∀ a ∈ U, ∀ b ∈ U, g a ≠ g u → g b ≠ g u → g a = g b := by
    intro a ha b hb hau hbu
    by_contra hab
    have hsub : ({g u, g a, g b} : Finset (Fin 6)) ⊆ U.image g := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with h | h | h
      · exact Finset.mem_image.mpr ⟨u, hu, h.symm⟩
      · exact Finset.mem_image.mpr ⟨a, ha, h.symm⟩
      · exact Finset.mem_image.mpr ⟨b, hb, h.symm⟩
    have huNot : g u ∉ ({g a, g b} : Finset (Fin 6)) := by
      simp [Ne.symm hau, Ne.symm hbu]
    have haNot : g a ∉ ({g b} : Finset (Fin 6)) := by
      simpa only [Finset.mem_singleton] using hab
    have hthree : ({g u, g a, g b} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem huNot, Finset.card_insert_of_notMem haNot]
      simp
    have hle := Finset.card_le_card hsub
    omega
  let F : Fin 6 → Fin 6 := fun c =>
    if c = g x then 1 else if c = g y then 2 else if c = g u then 0 else 5
  have hremaining : ∀ a ∈ T, g a ≠ g x → g a ≠ g y → a ∈ U := by
    intro a ha hax hay
    rcases hparts a ha with h | h | h
    · exact h
    · exact (hax (hgV a h)).elim
    · exact (hay (congrArg g h)).elim
  have hmatch : ∀ a ∈ T, ∀ b ∈ T, F (g a) = F (g b) ↔ g a = g b := by
    intro a ha b hb
    refine ⟨?_, congrArg F⟩
    intro he
    dsimp only [F] at he
    split_ifs at he <;>
      first
      | contradiction
      | (exfalso; revert he; decide)
      | exact (by assumption : g a = g x).trans (by assumption : g b = g x).symm
      | exact (by assumption : g a = g y).trans (by assumption : g b = g y).symm
      | exact (by assumption : g a = g u).trans (by assumption : g b = g u).symm
      | exact hlast a (hremaining a ha (by assumption) (by assumption))
          b (hremaining b hb (by assumption) (by assumption)) (by assumption) (by assumption)
  have hpalette : ∀ a ∈ U, F (g a) = 0 ∨ F (g a) = 2 ∨ F (g a) = 5 := by
    intro a ha
    simp only [F, ite_eq_right (hUx a ha)]
    split_ifs <;> decide
  have hallowed : ∀ a ∈ U, F (g a) = 2 → ∀ w ∈ S a, ¬ G.graph.Adj w y := by
    intro a ha h
    apply hmiss a ha
    by_contra hn
    simp only [F, ite_eq_right (hUx a ha), ite_eq_right hn] at h
    split_ifs at h <;> (revert h; decide)
  obtain ⟨d, hd, hdU, hdM⟩ :=
    varying_link_repaint G D M U y f (fun a => F (g a))
      hUD hUcard hCcard hf hU hy hM hpalette hallowed
  have hdT : ∀ a ∈ T, d a = F (g a) := by
    intro a ha
    rcases hparts a ha with haU | haV | hay
    · exact hdU a haU
    · rw [hdM a (Finset.mem_insert.mpr (Or.inr (hVM haV))), hV a haV]
      simp [F, hgV a haV]
    · rw [hay, hdM y (Finset.mem_insert.mpr (Or.inl rfl)), hy]
      simp [F, hyx]
  have hD : ∀ a, a ∉ B → a ∈ D := by
    intro a ha
    by_cases haA : a ∈ A
    · exact Finset.mem_union.mpr (Or.inl haA)
    · exact Finset.mem_union.mpr (Or.inr ((ht a).mpr ⟨haA, ha⟩))
  have hE : ∀ a, a ∉ A → a ∈ B ∪ T := by
    intro a ha
    by_cases haB : a ∈ B
    · exact Finset.mem_union.mpr (Or.inl haB)
    · exact Finset.mem_union.mpr (Or.inr ((ht a).mpr ⟨ha, haB⟩))
  apply PaperFour.Glue.partition_glue G 6 A B d g hsep
  · intro a ha b hb e
    exact hd a (hD a ha) b (hD b hb) e
  · intro a ha b hb e
    exact hg a (hE a ha) b (hE b hb) e
  · intro a ha ha' b hb hb'
    have haT := (ht a).mpr ⟨ha, ha'⟩
    have hbT := (ht b).mpr ⟨hb, hb'⟩
    rw [hdT a haT, hdT b hbT]
    exact hmatch a haT b hbT
theorem attachment_varying_link_separation : ∀ (G : Graph) (A B T U V P M : Finset (Fin G.n)) (x y : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let Q := insert y P; let Q₀ := insert y M; let conn := fun W : Finset (Fin G.n) => ∀ a ∈ W, ∀ b ∈ W, Within G.graph (fun w => w ∈ W) a b; let S := fun u => (D.erase y).filter (fun w => Within G.graph (fun v => v ∈ D.erase y ∧ (f v = 0 ∨ f v = 2)) u w); let C := fun u => (D \ Q₀).filter (fun w => Within G.graph (fun v => v ∈ D \ Q₀) u w); let H := D \ (Q ∪ U.biUnion S); let Z := H.filter (fun w => ∃ p ∈ P, G.graph.Adj p w); SevenColour.CriticalAt 6 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → T = U ∪ V ∪ {y} → U.card = 3 → V.card = 3 → Disjoint U V → y ∉ U ∪ V → x ∈ V → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → f a ≠ f b) → (∀ u ∈ U, f u = 0) → (∀ v ∈ V, f v = 1) → f y = 2 → P ⊆ M → M ⊆ D → P ∩ T = V.erase x → M ∩ T = V → conn P → (∀ w ∈ P, f w = 1 ∨ f w = 3) → (∀ w ∈ M, f w = 1 ∨ f w = 3 ∨ f w = 4) → (U.image C).card = 3 → ∀ X ⊆ H, x ∈ X → (X ∩ Z).Nonempty → conn X → ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ Within G.graph (fun w => w ∈ D \ (Q ∪ X)) u v := by
  classical
  intro G A B T U V P M x y f D Q Q₀ conn S C H Z hcrit
  have hc : G.Critical := by
    first
    | exact hcrit
    | exact?
    | apply (C21.Graph.critical_iff_paper2 G).mpr
      exact?
  have hn : ¬ G.graph.Colorable 6 := by
    have hp₂ := (C21.Graph.critical_iff_paper2 G).mp hc
    first
    | exact hp₂.1
    | exact hc.1
    | exact hcrit.1
    | exact?
  intro hsep ht hT hUcard hVcard hUV hyUV hxV hα hf hU hV hy
    hPM hMD hPT hMT hPconn hPcolors hMcolors hCcard
    X hX hxX hXZ hXconn u hu v hv huv hbad
  let W := P ∪ X
  let R := D \ insert y W
  have hR : R = D \ (Q ∪ X) := by
    ext w
    simp only [R, W, Q, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
    tauto
  have hUT : U ⊆ T := by
    intro a ha
    rw [hT]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ha)))
  have hyT : y ∈ T := by
    rw [hT]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
  have hyD : y ∈ D := Finset.mem_union.mpr (Or.inr hyT)
  have hyU : y ∉ U := fun h => hyUV (Finset.mem_union.mpr (Or.inl h))
  have hyV : y ∉ V := fun h => hyUV (Finset.mem_union.mpr (Or.inr h))
  have hVM : V ⊆ M := by
    intro a ha
    have h : a ∈ M ∩ T := hMT.symm ▸ ha
    exact (Finset.mem_inter.mp h).1
  have hUD : U ⊆ D \ insert y M := by
    intro a ha
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr (hUT ha)), ?_⟩
    intro h
    rcases Finset.mem_insert.mp h with he | hm
    · exact hyU (he ▸ ha)
    · exact Finset.disjoint_left.mp hUV ha
        (hMT ▸ Finset.mem_inter.mpr ⟨hm, hUT ha⟩)
  have hself : ∀ a ∈ U, a ∈ S a := by
    intro a ha
    have hae : a ∈ D.erase y := Finset.mem_erase.mpr
      ⟨fun he => hyU (he ▸ ha), Finset.mem_union.mpr (Or.inr (hUT ha))⟩
    exact Finset.mem_filter.mpr ⟨hae, .refl ⟨hae, Or.inl (hU a ha)⟩⟩
  have hXout : ∀ a ∈ X, a ∉ Q ∧ a ∉ U.biUnion S := by
    intro a ha
    exact ⟨fun h => (Finset.mem_sdiff.mp (hX ha)).2 (Finset.mem_union.mpr (Or.inl h)),
      fun h => (Finset.mem_sdiff.mp (hX ha)).2 (Finset.mem_union.mpr (Or.inr h))⟩
  have hyW : y ∉ W := by
    intro hw
    rcases Finset.mem_union.mp hw with hp | hx
    · have h : y ∈ V.erase x := hPT ▸ Finset.mem_inter.mpr ⟨hp, hyT⟩
      exact hyV (Finset.mem_erase.mp h).2
    · exact (hXout y hx).1 (Finset.mem_insert.mpr (Or.inl rfl))
  have hWD : W ⊆ D := by
    intro a ha
    rcases Finset.mem_union.mp ha with hp | hx
    · exact hMD (hPM hp)
    · exact (Finset.mem_sdiff.mp (hX hx)).1
  have hDB : Disjoint D B := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rcases Finset.mem_union.mp ha with haA | haT
    · exact Finset.disjoint_left.mp hsep.1 haA hb
    · exact ((ht a).mp haT).2 hb
  have hWT : ∀ a ∈ T, a ∈ W ↔ a ∈ V := by
    intro a ha
    constructor
    · intro haW
      rcases Finset.mem_union.mp haW with haP | haX
      · have h : a ∈ V.erase x := hPT ▸ Finset.mem_inter.mpr ⟨haP, ha⟩
        exact (Finset.mem_erase.mp h).2
      · have h : a ∈ U ∨ a ∈ V ∨ a = y := by
          simp only [hT, Finset.mem_union, Finset.mem_singleton] at ha
          tauto
        rcases h with haU | haV | hay
        · exact ((hXout a haX).2 (Finset.mem_biUnion.mpr ⟨a, haU, hself a haU⟩)).elim
        · exact haV
        · exact ((hXout a haX).1 (Finset.mem_insert.mpr (Or.inl hay))).elim
    · intro haV
      by_cases hax : a = x
      · exact Finset.mem_union.mpr (Or.inr (hax.symm ▸ hxX))
      · have haP : a ∈ P ∩ T := by
          rw [hPT]
          exact Finset.mem_erase.mpr ⟨hax, haV⟩
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp haP).1)
  obtain ⟨z, hz⟩ := hXZ
  obtain ⟨hzX, hzZ⟩ := Finset.mem_inter.mp hz
  obtain ⟨p, hpP, epz⟩ := (Finset.mem_filter.mp hzZ).2
  have hpW : p ∈ W := Finset.mem_union.mpr (Or.inl hpP)
  have hxW : x ∈ W := Finset.mem_union.mpr (Or.inr hxX)
  have hpne : p ≠ x := by
    intro e
    exact (hXout x hxX).1 (Finset.mem_insert.mpr (Or.inr (e ▸ hpP)))
  have hWconn : conn W := by
    have reach : ∀ a ∈ W, Within G.graph (fun w => w ∈ W) p a := by
      intro a ha
      rcases Finset.mem_union.mp ha with haP | haX
      · exact (hPconn p hpP a haP).mono
          (fun w hw => Finset.mem_union.mpr (Or.inl hw))
      · have ppz : Within G.graph (fun w => w ∈ W) p z :=
          .step (.refl hpW) epz (Finset.mem_union.mpr (Or.inr hzX))
        exact ppz.trans ((hXconn z hzX a haX).mono
          (fun w hw => Finset.mem_union.mpr (Or.inr hw)))
    intro a ha b hb
    exact (reach a ha).reverse.trans (reach b hb)
  have hTone : ∀ a ∈ T, a ∈ W → f a = 1 :=
    fun a ha hw => hV a ((hWT a ha).mp hw)
  have hTzero : ∀ a ∈ T, a ∈ R → f a = 0 := by
    intro a ha har
    have h : a ∈ U ∨ a ∈ V ∨ a = y := by
      simp only [hT, Finset.mem_union, Finset.mem_singleton] at ha
      tauto
    have hout : a ∉ insert y W := (Finset.mem_sdiff.mp har).2
    rcases h with haU | haV | hay
    · exact hU a haU
    · exact (hout (Finset.mem_insert.mpr (Or.inr ((hWT a ha).mpr haV)))).elim
    · exact (hout (Finset.mem_insert.mpr (Or.inl hay))).elim
  obtain ⟨g, hg, hgW, hgR, hgy⟩ :=
    varying_link_contract G D B T W y f hc hDB hWD hyT hyW hWconn
      ⟨p, hpW, x, hxW, hpne⟩ hTone hTzero hf
  have hgV : ∀ a ∈ V, g a = g x := by
    intro a ha
    have haT : a ∈ T := by
      rw [hT]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ha)))
    exact hgW a ((hWT a haT).mpr ha) x hxW
  have hSsub : ∀ a ∈ U, S a ⊆ R := by
    intro a ha w hw
    obtain ⟨hwE, pth⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwy, hwD⟩ := Finset.mem_erase.mp hwE
    have hwP : w ∉ P := by
      intro hp
      have hh := hPcolors w hp
      rcases pth.finish.2 with h | h <;> rw [h] at hh <;> revert hh <;> decide
    have hwX : w ∉ X := by
      intro hx
      exact (hXout w hx).2 (Finset.mem_biUnion.mpr ⟨a, ha, hw⟩)
    refine Finset.mem_sdiff.mpr ⟨hwD, ?_⟩
    intro hh
    rcases Finset.mem_insert.mp hh with he | hwW
    · exact hwy he
    · exact (Finset.mem_union.mp hwW).elim hwP hwX
  have hmiss : ∀ a ∈ U, g a = g y → ∀ w ∈ S a, ¬ G.graph.Adj w y := by
    intro a ha he w hw e
    have pth := (Finset.mem_filter.mp hw).2
    have liftPath : ∀ {b}, Within G.graph
        (fun z => z ∈ D.erase y ∧ (f z = 0 ∨ f z = 2)) a b →
        Within G.graph (fun z => z ∈ R) a b := by
      intro b pb
      induction pb with
      | refl h =>
        exact .refl (hSsub a ha (Finset.mem_filter.mpr ⟨h.1, .refl h⟩))
      | step q eq hz ih =>
        exact .step ih eq (hSsub a ha (Finset.mem_filter.mpr ⟨hz.1, .step q eq hz⟩))
    have hwzero : f w = 0 := by
      rcases pth.finish.2 with h | h
      · exact h
      · exact (hf w (Finset.mem_erase.mp pth.finish.1).2 y hyD e (h.trans hy.symm)).elim
    exact hgy w (hSsub a ha hw) hwzero e ((hgR a w (liftPath pth)).symm.trans he)
  have hbadR : Within G.graph (fun w => w ∈ R) u v := by
    rw [hR]
    exact hbad
  have huvColor : g u = g v := hgR u v hbadR
  exact hn (varying_link_glue G A B T U V M x y u v f g hsep ht hT hUD hVM
    hUcard hVcard hCcard hxV hu hv huv huvColor hα hf hU hV hy hMcolors hg hgV hmiss)

end PaperFour.AttachmentVaryingLinkSeparation

#print axioms PaperFour.AttachmentVaryingLinkSeparation.attachment_varying_link_separation
