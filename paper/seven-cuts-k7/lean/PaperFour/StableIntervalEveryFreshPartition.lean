import PaperFour.IntervalRecolouringFromStartSet
import PaperFour.WalkNodup
import PaperFour.IntervalSwap

namespace PaperFour.StableIntervalEveryFreshPartition
open C21 C21.Graph Finset
open scoped Classical
private theorem stable_walk_support {V : Type*} {Γ : SimpleGraph V}
    {B : V → Prop} {x y : V} (l : Γ.Walk x y) :
    (∀ w ∈ l.support, B w) →
      B x ∧ B y ∧ ∀ w ∈ l.support, Within Γ B x w := by
  induction l with
  | @nil a =>
    intro h
    have ha : B a := h a (by simp [SimpleGraph.Walk.support])
    refine ⟨ha, ha, ?_⟩
    intro w hw
    have hwa : w = a := by simpa [SimpleGraph.Walk.support] using hw
    rw [hwa]
    exact .refl ha
  | @cons a b c adj l ih =>
    intro h
    have ha : B a := h a (by simp [SimpleGraph.Walk.support])
    obtain ⟨hb, hc, hp⟩ := ih fun w hw =>
      h w (by simpa only [SimpleGraph.Walk.support, List.mem_cons] using
        (Or.inr hw : w = a ∨ w ∈ l.support))
    refine ⟨ha, hc, ?_⟩
    intro w hw
    change w ∈ a :: l.support at hw
    rcases List.mem_cons.mp hw with hwa | hwl
    · rw [hwa]
      exact .refl ha
    · exact ((Within.refl ha).step adj hb).trans (hp w hwl)
private theorem stable_merge_reversal (G : Graph)
    (D U : Finset (Fin G.n)) (p q z t : Fin G.n)
    (f g d : Fin G.n → Fin 6)
    (hg : ∀ a ∈ D, ∀ w ∈ D, G.graph.Adj a w → g a ≠ g w)
    (hd : ∀ a ∈ D, ∀ w ∈ D, G.graph.Adj a w → d a ≠ d w)
    (hfixed : ∀ w ∈ D, ∀ i ∈ ({1, 2, 3} : Finset (Fin 6)), g w = i ↔ f w = i)
    (hzD : z ∈ D) (htD : t ∈ D)
    (hfp : f p = 1) (hfq : f q = 1) (hfz : f z = 2)
    (hfU : ∀ u ∈ U, f u = 0)
    (hdp : d p = 1) (hdq : d q = 1) (hdt : d t = 1)
    (hdf : ∀ w ∈ D, d w = f w ∨ d w = Equiv.swap (1 : Fin 6) 3 (f w)) :
    ∃ e : Fin G.n → Fin 6,
      (∀ a ∈ D, ∀ w ∈ D, G.graph.Adj a w → e a ≠ e w) ∧
      e p = 1 ∧ e q = 1 ∧ e z = 2 ∧ e t = 1 ∧ ∀ u ∈ U, e u = g u := by
  classical
  let P : Fin G.n → Prop := fun w => f w = 1 ∨ f w = 3
  let e : Fin G.n → Fin 6 := fun w => if P w then d w else g w
  have hdP : ∀ w ∈ D, P w → d w = 1 ∨ d w = 3 := by
    intro w hw h
    change f w = 1 ∨ f w = 3 at h
    rcases hdf w hw with he | he
    · simpa only [he] using h
    · rw [he]
      rcases h with h | h
      · exact Or.inr (by rw [h, Equiv.swap_apply_left])
      · exact Or.inl (by rw [h, Equiv.swap_apply_right])
  have hgP : ∀ w ∈ D, ¬ P w → ¬ (g w = 1 ∨ g w = 3) := by
    intro w hw hn h
    apply hn
    exact h.imp ((hfixed w hw 1 (by simp)).mp) ((hfixed w hw 3 (by simp)).mp)
  have htP : P t := by
    by_contra hn
    have ht₁ : f t ≠ 1 := fun h => hn (Or.inl h)
    have ht₃ : f t ≠ 3 := fun h => hn (Or.inr h)
    rcases hdf t htD with he | he
    · exact ht₁ (he.symm.trans hdt)
    · rw [Equiv.swap_apply_of_ne_of_ne ht₁ ht₃] at he
      exact ht₁ (he.symm.trans hdt)
  have hzP : ¬ P z := by simp [P, hfz]
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha w hw adj
    by_cases hPa : P a <;> by_cases hPw : P w
    · simpa only [e, if_pos hPa, if_pos hPw] using hd a ha w hw adj
    · simp only [e, if_pos hPa, if_neg hPw]
      intro he
      apply hgP w hw hPw
      rw [← he]
      exact hdP a ha hPa
    · simp only [e, if_neg hPa, if_pos hPw]
      intro he
      apply hgP a ha hPa
      rw [he]
      exact hdP w hw hPw
    · simpa only [e, if_neg hPa, if_neg hPw] using hg a ha w hw adj
  · simpa only [e, if_pos (show P p from Or.inl hfp)] using hdp
  · simpa only [e, if_pos (show P q from Or.inl hfq)] using hdq
  · simpa only [e, if_neg hzP] using (hfixed z hzD 2 (by simp)).mpr hfz
  · simpa only [e, if_pos htP] using hdt
  · intro u hu
    have huP : ¬ P u := by simp [P, hfU u hu]
    simp only [e, if_neg huP]
private theorem stable_merge_fresh_classes (G : Graph)
    (D T : Finset (Fin G.n)) (C : Fin 3 → Finset (Fin G.n))
    (u : Fin 3 → Fin G.n) (f b : Fin G.n → Fin 6)
    (hf : ∀ a ∈ D, ∀ w ∈ D, G.graph.Adj a w → f a ≠ f w)
    (hu : ∀ i, u i ∈ C i)
    (hfu : ∀ i, f (u i) = 0)
    (hC : ∀ i, C i ⊆ D \ T)
    (hclosed : ∀ i, ∀ a ∈ C i, ∀ w ∈ D \ T, G.graph.Adj a w → w ∈ C i)
    (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hT : ∀ w ∈ T, f w ≠ 0 ∧ f w ≠ 5)
    (hb : ¬ Function.Injective (fun i => b (u i))) :
    ∃ g : Fin G.n → Fin 6,
      (∀ a ∈ D, ∀ w ∈ D, G.graph.Adj a w → g a ≠ g w) ∧
      (∀ w ∈ D, ∀ a ∈ ({1, 2, 3} : Finset (Fin 6)), g w = a ↔ f w = a) ∧
      ∀ i j, g (u i) = g (u j) ↔ b (u i) = b (u j) := by
  classical
  have hpair : ∃ i j : Fin 3, i ≠ j ∧ b (u i) = b (u j) := by
    by_contra hn
    apply hb
    intro i j he
    by_contra hij
    exact hn ⟨i, j, hij, he⟩
  obtain ⟨i, j, hij, hbij⟩ := hpair
  by_cases hall : ∀ l : Fin 3, b (u l) = b (u i)
  · refine ⟨f, hf, fun _ _ _ _ => Iff.rfl, ?_⟩
    intro l m
    simp only [hfu l, hfu m, hall l, hall m, eq_self_iff_true]
  · obtain ⟨k, hk⟩ := not_forall.mp hall
    have hki : k ≠ i := fun he => hk (congrArg (fun l => b (u l)) he)
    have hkj : k ≠ j := fun he =>
      hk ((congrArg (fun l => b (u l)) he).trans hbij.symm)
    have hcover (l : Fin 3) : l = i ∨ l = j ∨ l = k := by
      by_contra hn
      have hij' : i.val ≠ j.val := fun he => hij (Fin.ext he)
      have hki' : k.val ≠ i.val := fun he => hki (Fin.ext he)
      have hkj' : k.val ≠ j.val := fun he => hkj (Fin.ext he)
      have hli : l.val ≠ i.val := fun he => hn (Or.inl (Fin.ext he))
      have hlj : l.val ≠ j.val := fun he => hn (Or.inr (Or.inl (Fin.ext he)))
      have hlk : l.val ≠ k.val := fun he => hn (Or.inr (Or.inr (Fin.ext he)))
      have hi := i.isLt
      have hj := j.isLt
      have hk' := k.isLt
      have hl := l.isLt
      omega
    obtain ⟨d, hd, hdin, hdout, _⟩ :=
      PaperFour.IntervalSwap.interval_swap G D (C k) T f 0 5
        (hC k) (hclosed k) hT hf
    have hdu (l : Fin 3) : d (u l) = if l = k then 5 else 0 := by
      by_cases hl : l = k
      · subst l
        rw [if_pos rfl, hdin _ (hu k), hfu k, Equiv.swap_apply_left]
      · have hn : u l ∉ C k := fun hm =>
          (Finset.disjoint_left.mp (hdis l k hl)) (hu l) hm
        rw [if_neg hl, hdout _ hn, hfu l]
    have hbclass (l : Fin 3) : b (u l) = if l = k then b (u k) else b (u i) := by
      by_cases hl : l = k
      · simp [hl]
      · rw [if_neg hl]
        rcases hcover l with he | he | he
        · rw [he]
        · simpa only [he] using hbij.symm
        · exact (hl he).elim
    refine ⟨d, hd, ?_, ?_⟩
    · intro w hw a ha
      by_cases hwC : w ∈ C k
      · have ha₀ : a ≠ 0 := by
          intro he
          simp [he] at ha
        have ha₅ : a ≠ 5 := by
          intro he
          simp [he] at ha
        have haFix : Equiv.swap (0 : Fin 6) 5 a = a :=
          Equiv.swap_apply_of_ne_of_ne ha₀ ha₅
        rw [hdin _ hwC]
        exact ⟨fun he => (Equiv.swap (0 : Fin 6) 5).injective (he.trans haFix.symm),
          fun he => by rw [he, haFix]⟩
      · rw [hdout _ hwC]
    · intro l m
      rw [hdu l, hdu m, hbclass l, hbclass m]
      by_cases hl : l = k <;> by_cases hm : m = k <;>
        simp [hl, hm, hk, Ne.symm hk]
theorem stable_interval_every_fresh_partition : ∀ (G : Graph) (D U Q R₄ R₅ : Finset (Fin G.n)) (S : Fin G.n → Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let K := ({1,2,3} : Finset (Fin 6)); let N := D \ (Q ∪ R₄); let C := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w); let H := D \ (Q ∪ U.biUnion S); let proper := fun (g : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b; let rev := ∃ e, proper e ∧ e p = 1 ∧ e q = 1 ∧ e t = 1 ∧ (∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w)); p ≠ q → U ⊆ D → U.card = 3 → Q ∪ R₄ ∪ R₅ ⊆ D → z ∈ Q → t ∈ Q → proper f → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → (∀ w ∈ Q, f w = 2 ∨ f w = 3) → (∀ w ∈ R₄, f w = 1 ∨ f w = 4) → (∀ w ∈ R₅, f w = 1 ∨ f w = 5) → Within G.graph (fun w => w ∈ R₄) p q → Within G.graph (fun w => w ∈ R₅) p q → (∀ u ∈ U, u ∈ S u ∧ S u ⊆ D \ Q ∧ (∀ w ∈ S u, (f w = 0 ∨ f w = 2 ∨ f w = 3) ∧ Within G.graph (fun a => a ∈ S u) u w)) → (U.image C).card = 3 → (∀ X ⊆ H, p ∈ X → q ∈ X → (∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun w => w ∈ X) a b) → ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ Within G.graph (fun w => w ∈ D \ (Q ∪ X)) u v) → ∀ b : Fin G.n → Fin 6, ∃ g, proper g ∧ (∀ w ∈ D, ∀ i ∈ K, g w = i ↔ f w = i) ∧ (∀ u ∈ U, ∀ v ∈ U, g u = g v ↔ b u = b v) ∧ (rev → ∃ e, proper e ∧ e p = 1 ∧ e q = 1 ∧ e z = 2 ∧ e t = 1 ∧ (∀ u ∈ U, e u = g u)) := by
  classical
  intro G D U Q R₄ R₅ S p q z t f K N C H proper rev
  intro _ _ hcard hsets hz ht hf hU hp hq hfz hQ h₄ h₅ hp₄ hp₅ hS hcardC hsep b
  have hQRD : Q ∪ R₄ ⊆ D := fun _ hw => hsets (Finset.mem_union.mpr (Or.inl hw))
  have hQD : Q ⊆ D := fun _ hw => hQRD (Finset.mem_union.mpr (Or.inl hw))
  have hQR : ∀ w ∈ Q ∪ R₄, f w ≠ 0 ∧ f w ≠ 5 := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · rcases hQ w hw with h | h <;> simp [h]
    · rcases h₄ w hw with h | h <;> simp [h]
  have hSN : ∀ x ∈ U, S x ⊆ N := by
    intro x hx w hw
    obtain ⟨hwD, hwQ⟩ := Finset.mem_sdiff.mp ((hS x hx).2.1 hw)
    refine Finset.mem_sdiff.mpr ⟨hwD, ?_⟩
    intro hwQR
    rcases Finset.mem_union.mp hwQR with hwQ' | hw₄
    · exact hwQ hwQ'
    · have hc := ((hS x hx).2.2 w hw).1
      rcases h₄ w hw₄ with h | h <;> simp [h] at hc
  have hmemC (x w : Fin G.n) :
      w ∈ C x ↔ w ∈ N ∧ Within G.graph (fun a => a ∈ N) x w := Finset.mem_filter
  have hSC : ∀ x ∈ U, S x ⊆ C x := by
    intro x hx w hw
    exact (hmemC x w).mpr
      ⟨hSN x hx hw, ((hS x hx).2.2 w hw).2.mono (fun _ ha => hSN x hx ha)⟩
  have hCN : ∀ x, C x ⊆ N := fun x w hw => ((hmemC x w).mp hw).1
  have hclosed : ∀ x a, a ∈ C x → ∀ w ∈ N, G.graph.Adj a w → w ∈ C x := by
    intro x a ha w hw adj
    exact (hmemC x w).mpr ⟨hw, ((hmemC x a).mp ha).2.step adj hw⟩
  have hCinj : Set.InjOn C (↑U : Set (Fin G.n)) :=
    Finset.card_image_iff.mp (hcardC.trans hcard.symm)
  let E : (↑U : Type _) ≃ Fin 3 := Fintype.equivFinOfCardEq (by simpa using hcard)
  let u : Fin 3 → Fin G.n := fun i => (E.symm i).val
  have hu (i : Fin 3) : u i ∈ U := (E.symm i).property
  have hui : Function.Injective u := by
    intro i j h
    exact E.symm.injective (Subtype.ext h)
  have hus : ∀ x ∈ U, ∃ i, u i = x := by
    intro x hx
    exact ⟨E ⟨x, hx⟩, congrArg Subtype.val (E.symm_apply_apply ⟨x, hx⟩)⟩
  have hdis : ∀ i j : Fin 3, i ≠ j → Disjoint (C (u i)) (C (u j)) := by
    intro i j hij
    refine Finset.disjoint_left.mpr ?_
    intro w hi hj
    have hw := ((hmemC (u i) w).mp hi).2.trans ((hmemC (u j) w).mp hj).2.reverse
    apply hij
    apply hui
    apply hCinj (hu i) (hu j)
    ext a
    rw [hmemC, hmemC]
    exact ⟨fun h => ⟨h.1, hw.reverse.trans h.2⟩, fun h => ⟨h.1, hw.trans h.2⟩⟩
  have hpart : ∃ g, proper g ∧ (∀ w ∈ D, ∀ i ∈ K, g w = i ↔ f w = i) ∧
      ∀ i j, g (u i) = g (u j) ↔ b (u i) = b (u j) := by
    by_cases hb : Function.Injective (fun i => b (u i))
    · let J : Finset (Fin 6) := {4, 5, 0}
      let Z : Finset (Fin G.n) := {p}
      have hKJ : ∀ i ∈ K, i ∉ J := by
        intro i hi
        have hi' : i = 1 ∨ i = 2 ∨ i = 3 := by simpa [K] using hi
        rcases hi' with h | h | h <;> simp [h, J]
      have hQJ : ∀ w ∈ Q, f w ∉ J := by
        intro w hw
        rcases hQ w hw with h | h <;> simp [h, J]
      have hUnion : (univ : Finset (Fin 3)).biUnion (fun i => S (u i)) = U.biUnion S := by
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨u i, hu i, hi⟩
        · rintro ⟨x, hx, hw⟩
          obtain ⟨i, hi⟩ := hus x hx
          exact ⟨i, by simpa only [hi] using hw⟩
      have hRH : R₄ ∪ R₅ ⊆ H := by
        intro w hw
        have hwD : w ∈ D := by
          apply hsets
          rcases Finset.mem_union.mp hw with hr | hr
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hr)))
          · exact Finset.mem_union.mpr (Or.inr hr)
        have hc : f w = 1 ∨ f w = 4 ∨ f w = 5 := by
          rcases Finset.mem_union.mp hw with hr | hr
          · exact (h₄ w hr).imp id Or.inl
          · exact (h₅ w hr).imp id Or.inr
        refine Finset.mem_sdiff.mpr ⟨hwD, ?_⟩
        intro hw'
        rcases Finset.mem_union.mp hw' with hwQ | hwS
        · have hcQ := hQ w hwQ
          rcases hc with h | h | h <;> simp [h] at hcQ
        · obtain ⟨x, hx, hws⟩ := Finset.mem_biUnion.mp hwS
          have hcS := ((hS x hx).2.2 w hws).1
          rcases hc with h | h | h <;> simp [h] at hcS
      have h₄H : R₄ ⊆ H := fun _ hw => hRH (Finset.mem_union.mpr (Or.inl hw))
      have h₅H : R₅ ⊆ H := fun _ hw => hRH (Finset.mem_union.mpr (Or.inr hw))
      have hpH : p ∈ H := h₄H hp₄.start
      have hqH : q ∈ H := h₄H hp₄.finish
      have hZH : Z ⊆ H := by
        intro w hw
        have he : w = p := by simpa [Z] using hw
        simpa only [he] using hpH
      have hreach : ∃ s ∈ Z, Within G.graph (fun w => w ∈ H) s q :=
        ⟨p, by simp [Z], hp₄.mono (fun _ hw => h₄H hw)⟩
      have hwalk : ∀ s ∈ Z, ∀ l : G.graph.Walk s q, l.IsPath →
          l.support.toFinset ⊆ H → ∀ i j : Fin 3, i ≠ j →
          ¬ Within G.graph (fun w => w ∈ D \ (Q ∪ l.support.toFinset)) (u i) (u j) := by
        intro s hs l _ hl i j hij
        have hsp : s = p := by simpa [Z] using hs
        subst s
        obtain ⟨hpl, hql, hplw⟩ := stable_walk_support
          (B := fun w => w ∈ l.support.toFinset) l (fun _ hw => List.mem_toFinset.mpr hw)
        exact hsep _ hl hpl hql
          (fun a ha w hw => (hplw a (List.mem_toFinset.mp ha)).reverse.trans
            (hplw w (List.mem_toFinset.mp hw)))
          _ (hu i) _ (hu j) (fun he => hij (hui he))
      have hmandatory (v : Fin G.n)
          (hn : ¬ ∃ s ∈ Z, Within G.graph (fun w => w ∈ H.erase v) s q) :
          f v ∉ J := by
        have hforce (R : Finset (Fin G.n)) (hR : R ⊆ H)
            (hr : Within G.graph (fun w => w ∈ R) p q) : v ∈ R := by
          by_contra hvR
          apply hn
          refine ⟨p, by simp [Z], hr.mono ?_⟩
          intro w hw
          exact Finset.mem_erase.mpr ⟨fun he => hvR (he ▸ hw), hR hw⟩
        have hc₅ := h₅ v (hforce R₅ h₅H hp₅)
        rcases h₄ v (hforce R₄ h₄H hp₄) with h | h
        · simp [J, h]
        · simp [h] at hc₅
      have hsets' : Q ∪ (Q ∪ R₄) ⊆ D := by
        rw [← Finset.union_assoc, Finset.union_self]
        exact hQRD
      have hdata : ∀ i : Fin 3,
          u i ∈ S (u i) ∧ f (u i) = 0 ∧ S (u i) ⊆ C (u i) ∧
          C (u i) ⊆ D \ (Q ∪ R₄) ∧ S (u i) ⊆ D \ Q ∧
          (∀ w ∈ S (u i), Within G.graph (fun a => a ∈ S (u i)) (u i) w ∧
            (f w ∈ J → f w = 0)) ∧
          ∀ a ∈ C (u i), ∀ w ∈ D \ (Q ∪ R₄), G.graph.Adj a w → w ∈ C (u i) := by
        intro i
        obtain ⟨hi, hiD, hiS⟩ := hS _ (hu i)
        refine ⟨hi, hU _ (hu i), hSC _ (hu i), hCN _, hiD, ?_, hclosed _⟩
        intro w hw
        obtain ⟨hc, hr⟩ := hiS w hw
        refine ⟨hr, ?_⟩
        intro hwJ
        rcases hc with h | h | h
        · exact h
        · simp [J, h] at hwJ
        · simp [J, h] at hwJ
      let ξ : Fin 3 → Fin 6 := fun i => if i = 0 then 0 else if i = 1 then 4 else 5
      have hξ : Function.Injective ξ := by
        intro i j he
        fin_cases i <;> fin_cases j <;> first | rfl | (simp [ξ] at he)
      have hξJ : ∀ i, ξ i ∈ J := by
        intro i
        by_cases h0 : i = 0
        · simp [ξ, J, h0]
        · by_cases h1 : i = 1 <;> simp [ξ, J, h0, h1]
      have replay :=
        PaperFour.IntervalRecolouringFromStartSet.interval_recolouring_from_start_set
          G D Q (Q ∪ R₄) Z q (fun i => S (u i)) (fun i => C (u i)) u f 4 5 0
      try dsimp only at replay
      simp only [hUnion] at replay
      obtain ⟨d, hd, hdK, hdu⟩ := replay (by decide) hsets' hQJ
        (fun w hw => ⟨(hQR w hw).2, (hQR w hw).1⟩) hf hdata hdis
        hZH hqH hreach hwalk (fun v hv => hmandatory v (Finset.mem_filter.mp hv).2)
        ξ hξ hξJ
      refine ⟨d, hd, fun w hw i hi => hdK w hw i (hKJ i hi), ?_⟩
      intro i j
      constructor
      · intro he
        have hij : i = j := hξ ((hdu i).symm.trans (he.trans (hdu j)))
        rw [hij]
      · intro he
        have hij : i = j := hb he
        rw [hij]
    · exact stable_merge_fresh_classes G D (Q ∪ R₄) (fun i => C (u i)) u f b hf
        (fun i => hSC _ (hu i) (hS _ (hu i)).1) (fun i => hU _ (hu i))
        (fun i => hCN (u i)) (fun i => hclosed (u i)) hdis hQR hb
  obtain ⟨g, hg, hgK, hgu⟩ := hpart
  refine ⟨g, hg, hgK, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨i, hi⟩ := hus x hx
    obtain ⟨j, hj⟩ := hus y hy
    simpa only [hi, hj] using hgu i j
  · rintro ⟨d, hd, hdp, hdq, hdt, hdf⟩
    exact stable_merge_reversal G D U p q z t f g d hg hd hgK (hQD hz) (hQD ht)
      hp hq hfz hU hdp hdq hdt hdf

end PaperFour.StableIntervalEveryFreshPartition

#print axioms PaperFour.StableIntervalEveryFreshPartition.stable_interval_every_fresh_partition
