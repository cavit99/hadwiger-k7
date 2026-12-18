import PaperFour.SwitchOne
import PaperFour.IntervalSwap
import PaperFour.TripleDominate

namespace PaperFour.SeparatorOptionalArmFamilyAndPaint
open C21 C21.Graph Finset
open scoped Classical
theorem separator_optional_arm_family_and_paint : ∀ (G : Graph) (D T U R L : Finset (Fin G.n)) (p q z t c : Fin G.n) (C : Fin G.n → Finset (Fin G.n)) (f : Fin G.n → Fin 6), let conn := fun S : Finset (Fin G.n) => ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b; let touch := fun S S' : Finset (Fin G.n) => ∃ a ∈ S, ∃ b ∈ S', G.graph.Adj a b; let proper := fun g : Fin G.n → Fin 6 => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b; let fixed := fun g : Fin G.n → Fin 6 => g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ g t = 3; let fresh := fun i : Fin 6 => i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3; [p,q,z,t].Nodup → T = U ∪ {p,q,z,t} → Disjoint U {p,q,z,t} → U.card = 3 → c ∈ U → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → R ∪ L ⊆ D → R ∩ T = {p,q} → L ∩ T = {z,t} → proper f → fixed f → (∀ a ∈ U, f a = 0) → (∀ a ∈ R, f a = 1 ∨ f a = 4) → (∀ a ∈ L, f a = 2 ∨ f a = 3) → (∀ a ∈ U, C a ∩ T = {a} ∧ C a ⊆ D \ (R ∪ L) ∧ (∀ x ∈ C a, ∀ y ∈ D, y ∉ C a → G.graph.Adj x y → y ∈ R ∪ L)) → (∀ a ∈ U, ∀ b ∈ U, a ≠ b → G.Separated (C a) (C b)) → (∀ a ∈ U, ¬ touch {a} {p,q} → (∃ K : Finset (Fin G.n), a ∈ K ∧ K ⊆ C a ∧ conn K ∧ (∀ w ∈ K, f w = 0 ∨ f w = 1) ∧ touch K R) ∨ ∀ y ∈ R, ¬ Within G.graph (fun w => w ∈ D ∧ (f w = 0 ∨ f w = 1)) a y) → ∃ (M : Fin G.n → Finset (Fin G.n)) (Kc : Finset (Fin G.n)), (∀ a ∈ U, a ∈ M a ∧ M a ⊆ C a ∧ M a ∩ T = {a} ∧ conn (M a)) ∧ M c = insert c Kc ∧ Kc ⊆ C c ∧ (∀ w ∈ Kc, f w = 0 ∨ f w = 1) ∧ (Kc.Nonempty → touch Kc R) ∧ (∀ a ∈ U, ∀ b ∈ U, ¬ touch (M a) R → ¬ touch (M b) R → a = b) ∧ (∀ a ∈ U, ¬ touch (M a) R → ∀ b : Fin G.n → Fin 6, (∀ w ∈ U.erase a, fresh (b w)) → ∃ g : Fin G.n → Fin 6, proper g ∧ fixed g ∧ g a = 1 ∧ ∀ w ∈ U.erase a, g w = b w) := by
  classical
  intro G D T U R L p q z t c C f conn touch proper fixed fresh
  intro hnd hT _ hU hc hα hD hRT hLT hf hfix h0 hR hL hC hsep harms
  have pq : ∀ v ∈ ({p,q} : Finset (Fin G.n)), v ∈ R ∧ v ∈ T := by
    intro v hv
    rw [← hRT] at hv
    exact Finset.mem_inter.mp hv
  have zt : ∀ v ∈ ({z,t} : Finset (Fin G.n)), v ∈ L ∧ v ∈ T := by
    intro v hv
    rw [← hLT] at hv
    exact Finset.mem_inter.mp hv
  have hpR := (pq p (by simp)).1
  have hqR := (pq q (by simp)).1
  have hzL := (zt z (by simp)).1
  have htL := (zt t (by simp)).1
  have own : ∀ a ∈ U, a ∈ C a ∧ a ∈ T := by
    intro a ha
    have hm : a ∈ C a ∩ T := by rw [(hC a ha).1]; simp
    exact Finset.mem_inter.mp hm
  have outside : ∀ a ∈ U, ∀ v ∈ R ∪ L, v ∉ C a := by
    intro a ha v hv hvC
    exact (Finset.mem_sdiff.mp ((hC a ha).2.1 hvC)).2 hv
  have apart : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a ∉ C b := by
    intro a ha b hb hab
    exact fun hm => Finset.disjoint_left.mp (hsep a ha b hb hab).1 (own a ha).1 hm
  let noPath := fun a =>
    ∀ y ∈ R, ¬ Within G.graph (fun w => w ∈ D ∧ (f w = 0 ∨ f w = 1)) a y
  let spec := fun a (K : Finset (Fin G.n)) =>
    K ⊆ C a ∧ conn (insert a K) ∧ (∀ w ∈ K, f w = 0 ∨ f w = 1) ∧
    (K.Nonempty → touch K R) ∧ (¬ touch (insert a K) R → noPath a)
  have emptyCase (a : Fin G.n) (hn : ¬ touch {a} R → noPath a) : spec a ∅ := by
    refine ⟨by simp, ?_, by simp, by simp, hn⟩
    intro x hx y hy
    have ex : x = a := by simpa using hx
    have ey : y = a := by simpa using hy
    rw [ex, ey]
    exact Within.refl (by simp)
  have choices : ∀ a : Fin G.n, ∃ K, a ∈ U → spec a K := by
    intro a
    by_cases ha : a ∈ U
    · by_cases hs : touch {a} {p,q}
      · refine ⟨∅, fun _ => emptyCase a ?_⟩
        intro hm
        obtain ⟨x, hx, y, hy, e⟩ := hs
        exact (hm ⟨x, hx, y, (pq y hy).1, e⟩).elim
      · rcases harms a ha hs with ⟨K, haK, hsub, hconn, hcol, htch⟩ | hn
        · refine ⟨K, fun _ => ⟨hsub, ?_, hcol, fun _ => htch, ?_⟩⟩
          · simpa only [Finset.insert_eq_of_mem haK] using hconn
          · intro hm
            exact (hm (by simpa only [Finset.insert_eq_of_mem haK] using htch)).elim
        · exact ⟨∅, fun _ => emptyCase a (fun _ => hn)⟩
    · exact ⟨∅, fun hm => (ha hm).elim⟩
  choose K hK using choices
  let M := fun a => insert a (K a)
  have hM : ∀ a ∈ U, a ∈ M a ∧ M a ⊆ C a ∧ M a ∩ T = {a} ∧ conn (M a) := by
    intro a ha
    have hs : M a ⊆ C a := by
      intro v hv
      rcases Finset.mem_insert.mp hv with e | hv
      · rw [e]
        exact (own a ha).1
      · exact (hK a ha).1 hv
    refine ⟨by simp [M], hs, ?_, (hK a ha).2.1⟩
    ext v
    constructor
    · intro hv
      rw [← (hC a ha).1]
      exact Finset.mem_inter.mpr ⟨hs (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩
    · intro hv
      rw [Finset.mem_singleton.mp hv]
      exact Finset.mem_inter.mpr ⟨by simp [M], (own a ha).2⟩
  refine ⟨M, K c, hM, rfl, (hK c hc).1, (hK c hc).2.2.1, (hK c hc).2.2.2.1, ?_, ?_⟩
  · intro a ha b hb hma hmb
    by_contra hab
    let S : Finset (Fin G.n) := {a,b,p,q}
    have splitS : ∀ v, v ∈ S ↔ v ∈ ({a,b} : Finset (Fin G.n)) ∨
        v ∈ ({p,q} : Finset (Fin G.n)) := by
      intro v
      simp [S, or_assoc]
    have leftS : ∀ v ∈ ({a,b} : Finset (Fin G.n)),
        v ∈ U ∧ v ∈ D ∧ v ∈ T := by
      intro v hv
      have hvU : v ∈ U := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with e | e
        · simpa only [e] using ha
        · simpa only [e] using hb
      exact ⟨hvU, (Finset.mem_sdiff.mp ((hC v hvU).2.1 (own v hvU).1)).1, (own v hvU).2⟩
    have rightCol : ∀ v ∈ ({p,q} : Finset (Fin G.n)), f v = 1 := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with e | e
      · rw [e]; exact hfix.1
      · rw [e]; exact hfix.2.1
    have cross : ∀ v ∈ ({a,b} : Finset (Fin G.n)),
        ∀ w ∈ ({p,q} : Finset (Fin G.n)), ¬ G.graph.Adj v w := by
      intro v hv w hw e
      have hwr := (pq w hw).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv
      · rw [hv] at e
        exact hma ⟨a, (hM a ha).1, w, hwr, e⟩
      · rw [hv] at e
        exact hmb ⟨b, (hM b hb).1, w, hwr, e⟩
    have hsub : S ⊆ T := by
      intro v hv
      rcases (splitS v).mp hv with hv | hv
      · exact (leftS v hv).2.2
      · exact (pq v hv).2
    have hind : G.graph.IsIndepSet (↑S : Set (Fin G.n)) := by
      intro v hv w hw _ e
      change v ∈ S at hv
      change w ∈ S at hw
      rcases (splitS v).mp hv with hv | hv <;> rcases (splitS w).mp hw with hw | hw
      · exact hf v (leftS v hv).2.1 w (leftS w hw).2.1 e
          ((h0 v (leftS v hv).1).trans (h0 w (leftS w hw).1).symm)
      · exact cross v hv w hw e
      · exact cross w hw v hv e.symm
      · exact hf v (hD (Finset.mem_union_left _ (pq v hv).1))
          w (hD (Finset.mem_union_left _ (pq w hw).1)) e
          ((rightCol v hv).trans (rightCol w hw).symm)
    have hne : ∀ v ∈ U, ∀ w ∈ ({p,q} : Finset (Fin G.n)), v ≠ w := by
      intro v hv w hw e
      exact outside v hv v (Finset.mem_union_left _ (e.symm ▸ (pq w hw).1)) (own v hv).1
    have hpq : p ≠ q := by
      intro e
      rw [e] at hnd
      simp at hnd
    have hcard : S.card = 4 := by
      simp [S, Finset.card_insert_of_notMem, hab, hpq,
        hne a ha p (by simp), hne a ha q (by simp),
        hne b hb p (by simp), hne b hb q (by simp)]
    have hbound := hα S hsub hind
    rw [hcard] at hbound
    omega
  · intro a ha hm b hb
    have hn : noPath a := (hK a ha).2.2.2.2 hm
    have stays : ∀ {v}, Within G.graph (fun w => w ∈ D ∧ (f w = 0 ∨ f w = 1)) a v →
        v ∈ C a := by
      intro v path
      induction path with
      | refl => exact (own a ha).1
      | step path adj hv ih =>
        by_contra hout
        rcases Finset.mem_union.mp ((hC a ha).2.2 _ ih _ hv.1 hout adj) with hr | hl
        · exact hn _ hr (.step path adj hv)
        · rcases hL _ hl with e | e <;> rcases hv.2 with e' | e' <;>
            have hbad := e.symm.trans e' <;> revert hbad <;> decide
    have haD := (Finset.mem_sdiff.mp ((hC a ha).2.1 (own a ha).1)).1
    have hne : f a ≠ f p := by rw [h0 a ha, hfix.1]; decide
    have hs := PaperFour.SwitchOne.switch_one G D f a p haD
      (hD (Finset.mem_union_left _ hpR)) hne hf
    rw [h0 a ha, hfix.1] at hs
    obtain ⟨d, hd, hdin, hdout⟩ := hs
    have da : d a = 1 := by
      simpa [h0 a ha, Equiv.swap_apply_def] using
        hdin a haD (.refl ⟨haD, Or.inl (h0 a ha)⟩)
    have keep : ∀ v ∈ D, v ∉ C a → d v = f v := by
      intro v hv ho
      exact hdout v hv (fun h => ho (stays h))
    have keepQ : ∀ v ∈ R ∪ L, d v = f v :=
      fun v hv => keep v (hD hv) (outside a ha v hv)
    have df : fixed d := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (keepQ p (Finset.mem_union_left _ hpR)).trans hfix.1
      · exact (keepQ q (Finset.mem_union_left _ hqR)).trans hfix.2.1
      · exact (keepQ z (Finset.mem_union_right _ hzL)).trans hfix.2.2.1
      · exact (keepQ t (Finset.mem_union_right _ htL)).trans hfix.2.2.2
    have d0 : ∀ v ∈ U.erase a, d v = 0 := by
      intro v hv
      obtain ⟨hne, hvU⟩ := Finset.mem_erase.mp hv
      exact (keep v (Finset.mem_sdiff.mp ((hC v hvU).2.1 (own v hvU).1)).1
        (apart v hvU a ha hne)).trans (h0 v hvU)
    have htwo : (U.erase a).card = 2 := by
      rw [Finset.card_erase_of_mem ha, hU]
    obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp htwo
    have hx : x ∈ U.erase a := by rw [hpair]; simp
    have hy : y ∈ U.erase a := by rw [hpair]; simp
    obtain ⟨hya, hyU⟩ := Finset.mem_erase.mp hy
    have swapFixed (i j : Fin 6) (hi : fresh i) (hj : fresh j) :
        (Equiv.swap i j) 1 = 1 ∧ (Equiv.swap i j) 2 = 2 ∧ (Equiv.swap i j) 3 = 3 := by
      exact ⟨Equiv.swap_apply_of_ne_of_ne hi.1.symm hj.1.symm,
        Equiv.swap_apply_of_ne_of_ne hi.2.1.symm hj.2.1.symm,
        Equiv.swap_apply_of_ne_of_ne hi.2.2.symm hj.2.2.symm⟩
    have paint (e : Fin G.n → Fin 6) (he : proper e) (hef : fixed e) (hea : e a = 1)
        (σ : Equiv.Perm (Fin 6)) (hσ : σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3)
        (hex : σ (e x) = b x) (hey : σ (e y) = b y) :
        ∃ g : Fin G.n → Fin 6, proper g ∧ fixed g ∧ g a = 1 ∧
          ∀ w ∈ U.erase a, g w = b w := by
      refine ⟨fun v => σ (e v), ?_, ?_, ?_, ?_⟩
      · intro u hu v hv adj eq
        exact he u hu v hv adj (σ.injective eq)
      · exact ⟨(congrArg σ hef.1).trans hσ.1, (congrArg σ hef.2.1).trans hσ.1,
          (congrArg σ hef.2.2.1).trans hσ.2.1, (congrArg σ hef.2.2.2).trans hσ.2.2⟩
      · exact (congrArg σ hea).trans hσ.1
      · intro w hw
        rw [hpair] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with eq | eq
        · rw [eq]; exact hex
        · rw [eq]; exact hey
    let σ := Equiv.swap (0 : Fin 6) (b x)
    have hσ := swapFixed 0 (b x) (by decide) (hb x hx)
    have hσx : σ 0 = b x := Equiv.swap_apply_left _ _
    by_cases hsame : b x = b y
    · exact paint d hd df da σ hσ ((congrArg σ (d0 x hx)).trans hσx)
        ((congrArg σ (d0 y hy)).trans (hσx.trans hsame))
    · have hclosed : ∀ u ∈ C y, ∀ v ∈ D \ (R ∪ L),
          G.graph.Adj u v → v ∈ C y := by
        intro u hu v hv adj
        by_contra hvC
        exact (Finset.mem_sdiff.mp hv).2 ((hC y hyU).2.2 u hu v (Finset.mem_sdiff.mp hv).1 hvC adj)
      have havoid : ∀ v ∈ R ∪ L, d v ≠ 0 ∧ d v ≠ 5 := by
        intro v hv
        rw [keepQ v hv]
        rcases Finset.mem_union.mp hv with hr | hl
        · rcases hR v hr with eq | eq <;> rw [eq] <;> decide
        · rcases hL v hl with eq | eq <;> rw [eq] <;> decide
      obtain ⟨e, he, hein, heout, _⟩ :=
        PaperFour.IntervalSwap.interval_swap G D (C y) (R ∪ L) d 0 5
          (hC y hyU).2.1 hclosed havoid hd
      have ef : fixed e := by
        exact ⟨(heout p (outside y hyU p (Finset.mem_union_left _ hpR))).trans df.1,
          (heout q (outside y hyU q (Finset.mem_union_left _ hqR))).trans df.2.1,
          (heout z (outside y hyU z (Finset.mem_union_right _ hzL))).trans df.2.2.1,
          (heout t (outside y hyU t (Finset.mem_union_right _ htL))).trans df.2.2.2⟩
      have ea : e a = 1 := (heout a (apart a ha y hyU hya.symm)).trans da
      have ex : e x = 0 :=
        (heout x (apart x (Finset.mem_erase.mp hx).2 y hyU hxy)).trans (d0 x hx)
      have ey : e y = 5 := by
        rw [hein y (own y hyU).1, d0 y hy, Equiv.swap_apply_left]
      let j := σ 5
      have hj : fresh j := by
        refine ⟨?_, ?_, ?_⟩
        · exact fun eq => (by decide : (5 : Fin 6) ≠ 1) (σ.injective (eq.trans hσ.1.symm))
        · exact fun eq => (by decide : (5 : Fin 6) ≠ 2) (σ.injective (eq.trans hσ.2.1.symm))
        · exact fun eq => (by decide : (5 : Fin 6) ≠ 3) (σ.injective (eq.trans hσ.2.2.symm))
      have hjx : b x ≠ j := by
        intro eq
        exact (by decide : (0 : Fin 6) ≠ 5) (σ.injective (hσx.trans eq))
      let τ := Equiv.swap j (b y)
      have hτ := swapFixed j (b y) hj (hb y hy)
      refine paint e he ef ea (σ.trans τ) ?_ ?_ ?_
      · exact ⟨(congrArg τ hσ.1).trans hτ.1, (congrArg τ hσ.2.1).trans hτ.2.1,
          (congrArg τ hσ.2.2).trans hτ.2.2⟩
      · change τ (σ (e x)) = b x
        rw [ex, hσx]
        exact Equiv.swap_apply_of_ne_of_ne hjx hsame
      · change τ (σ (e y)) = b y
        rw [ey]
        exact Equiv.swap_apply_left _ _

end PaperFour.SeparatorOptionalArmFamilyAndPaint

#print axioms PaperFour.SeparatorOptionalArmFamilyAndPaint.separator_optional_arm_family_and_paint
