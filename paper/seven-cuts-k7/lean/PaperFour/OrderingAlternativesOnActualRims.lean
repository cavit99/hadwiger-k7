import PaperFour.OrderingTwoBlockPartitionOnActualRoute
import PaperFour.OrderingFreshFromMandatoryClasses
import PaperFour.StableIntervalEveryFreshPartition
import PaperFour.ReachBlock

namespace PaperFour.OrderingAlternativesOnActualRims
open C21 C21.Graph Finset
open scoped Classical
theorem ordering_alternatives_on_actual_rims : ∀ (G : Graph) (T A B U R S : Finset (Fin G.n)) (p q z t : Fin G.n) (l : G.graph.Walk z t) (f : Fin G.n → Fin 6), let D := A ∪ T; let L := l.support.toFinset; let proper := fun (F : Finset (Fin G.n)) (g : Fin G.n → Fin 6) => ∀ a b : Fin G.n, a ∈ F ∪ T → b ∈ F ∪ T → G.graph.Adj a b → g a ≠ g b; let fixed := fun (g : Fin G.n → Fin 6) => g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ g t = 3; let merged := fun (g : Fin G.n → Fin 6) => g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ g t = 1; let rev := ∃ e : Fin G.n → Fin 6, proper A e ∧ merged e ∧ ∀ w : Fin G.n, w ∈ D → e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w); let mode := fun (g : Fin G.n → Fin 6) => fixed g ∨ (merged g ∧ rev); let paint := fun (a : Fin G.n → Fin 6) => ∃ g : Fin G.n → Fin 6, proper A g ∧ fixed g ∧ (∀ u : Fin G.n, u ∈ U → g u = a u) ∧ (rev → ∃ e : Fin G.n → Fin 6, proper A e ∧ merged e ∧ ∀ u : Fin G.n, u ∈ U → e u = a u); let sees := fun (a : Fin G.n) => G.graph.Adj a p ∨ G.graph.Adj a q; SevenColour.CriticalAt 6 G → A.Nonempty → B.Nonempty → G.Separated A B → (∀ w : Fin G.n, w ∈ T ↔ w ∉ A ∧ w ∉ B) → [p,q,z,t].Nodup → T = U ∪ {p,q,z,t} → Disjoint U {p,q,z,t} → U.card = 3 → (∀ I : Finset (Fin G.n), I ⊆ T → G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → proper A f → fixed f → (∀ u : Fin G.n, u ∈ U → f u = 0) → sees z → ¬ G.graph.Adj z t → (sees t ∨ rev) → l.IsPath → R ∪ S ⊆ D → L ⊆ D \ R → R ∩ T = {p,q} → L ∩ T = {z,t} → (∀ a b : Fin G.n, a ∈ R → b ∈ R → Within G.graph (fun (w : Fin G.n) => w ∈ R) a b) → Within G.graph (fun (w : Fin G.n) => w ∈ S) p q → (∀ w : Fin G.n, w ∈ R → f w = 1 ∨ f w = 4) → (∀ w : Fin G.n, w ∈ S → f w = 1 ∨ f w = 5) → (∀ w : Fin G.n, w ∈ L → f w = 2 ∨ f w = 3) → ((∃ I J : Finset (Fin G.n), I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧ I ∪ J = U ∧ paint (fun (w : Fin G.n) => if w ∈ I then 0 else 5) ∧ ∃ b c : Fin G.n → Fin 6, proper B b ∧ proper B c ∧ mode b ∧ fixed c ∧ (∀ u : Fin G.n, u ∈ I → b u = 2 ∧ c u ≠ 2) ∧ (∀ u : Fin G.n, u ∈ J → c u = 3 ∧ b u ≠ b t) ∧ (∀ u v : Fin G.n, u ∈ J → v ∈ J → b u = b v) ∧ (∀ u v : Fin G.n, u ∈ I → v ∈ I → c u = c v)) ∨ ((∀ a : Fin G.n → Fin 6, (∀ u : Fin G.n, u ∈ U → a u ∈ ({0,4,5} : Finset (Fin 6))) → paint a) ∧ ∃ b c : Fin G.n → Fin 6, ∃ u v : Fin G.n, proper B b ∧ proper B c ∧ mode b ∧ fixed c ∧ u ∈ U ∧ v ∈ U ∧ b u = 2 ∧ c v = 3)) ∧ (sees t → ∃ u v : Fin G.n, u ∈ U ∧ v ∈ U ∧ u ≠ v ∧ ¬ G.graph.Adj u z ∧ ¬ G.graph.Adj v t) := by
  intro G T A B U R S p q z t l f
  dsimp only
  intro hcrit hA hB hsep hT hnod hTU hdis hUcard hind hf hfix hfU hzp hzt htr hpath
    hRS hLR hRT hLT hconnR hconnS hfR hfS hfL
  let D := A ∪ T
  let L := l.support.toFinset
  let proper := fun (F : Finset (Fin G.n)) (g : Fin G.n → Fin 6) =>
    ∀ a b : Fin G.n, a ∈ F ∪ T → b ∈ F ∪ T → G.graph.Adj a b → g a ≠ g b
  let fixed := fun (g : Fin G.n → Fin 6) => g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ g t = 3
  let merged := fun (g : Fin G.n → Fin 6) => g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ g t = 1
  let sees := fun (a : Fin G.n) => G.graph.Adj a p ∨ G.graph.Adj a q
  let rev := ∃ e : Fin G.n → Fin 6, proper A e ∧ merged e ∧
    ∀ w : Fin G.n, w ∈ D → e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w)
  let rev' := ∃ e : Fin G.n → Fin 6, proper A e ∧ e p = 1 ∧ e q = 1 ∧ e t = 1 ∧
    ∀ w : Fin G.n, w ∈ D → e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w)
  let C := fun u : Fin G.n =>
    (D \ (R ∪ L)).filter (fun w => Within G.graph (fun v => v ∈ D \ (R ∪ L)) u w)
  let Su := fun u : Fin G.n =>
    (D \ L).filter (fun w => Within G.graph (fun v => v ∈ D \ L ∧ (f v = 0 ∨ f v = 2 ∨ f v = 3)) u w)
  let H := D \ (L ∪ U.biUnion Su)
  have hUT : U ⊆ T := by
    intro w hw
    rw [hTU]
    exact mem_union_left _ hw
  have hTD : T ⊆ D := subset_union_right
  have hUD : U ⊆ D := fun w hw => hTD (hUT hw)
  have hpT : p ∈ T := by
    rw [hTU]
    exact mem_union_right _ (by simp)
  have hqT : q ∈ T := by
    rw [hTU]
    exact mem_union_right _ (by simp)
  have hzT : z ∈ T := by
    rw [hTU]
    exact mem_union_right _ (by simp)
  have htT : t ∈ T := by
    rw [hTU]
    exact mem_union_right _ (by simp)
  have hpq : p ≠ q := by
    have h1 := (List.nodup_cons.mp hnod).1
    intro h
    apply h1
    simp [h]
  have hRD : R ⊆ D := fun w hw => hRS (mem_union_left _ hw)
  have hSD : S ⊆ D := fun w hw => hRS (mem_union_right _ hw)
  have hLD : L ⊆ D := fun w hw => (mem_sdiff.mp (hLR hw)).1
  have hpR : p ∈ R := by
    have : p ∈ R ∩ T := by rw [hRT]; simp
    exact (mem_inter.mp this).1
  have hqR : q ∈ R := by
    have : q ∈ R ∩ T := by rw [hRT]; simp
    exact (mem_inter.mp this).1
  have hzL : z ∈ L := by
    have : z ∈ L ∩ T := by rw [hLT]; simp
    exact (mem_inter.mp this).1
  have htL : t ∈ L := by
    have : t ∈ L ∩ T := by rw [hLT]; simp
    exact (mem_inter.mp this).1
  have hu_not_L : ∀ u ∈ U, u ∉ L := by
    intro u huU huL
    have huLT : u ∈ L ∩ T := mem_inter.mpr ⟨huL, hUT huU⟩
    rw [hLT] at huLT
    exact disjoint_left.mp hdis huU (by simp at huLT; rcases huLT with rfl | rfl <;> simp)
  have hu_in_Su : ∀ u ∈ U, u ∈ Su u := by
    intro u huU
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hUD huU, hu_not_L u huU⟩, ?_⟩
    exact Within.refl ⟨mem_sdiff.mpr ⟨hUD huU, hu_not_L u huU⟩, Or.inl (hfU u huU)⟩
  have hrev_to : rev → rev' := fun ⟨e, he, ⟨hep, heq, _, het⟩, hsw⟩ => ⟨e, he, hep, heq, het, hsw⟩
  have hrev_from : rev' → rev := by
    rintro ⟨e, he, hep, heq, het, hsw⟩
    refine ⟨e, he, ⟨hep, heq, ?_, het⟩, hsw⟩
    have hez := hsw z (hTD hzT)
    rw [hfix.2.2.1] at hez
    rcases hez with h | h
    · exact h
    · exact h.trans (by decide)
  have hwithin_left : ∀ {P : Fin G.n → Prop} {x y : Fin G.n}, Within G.graph P x y → P x := by
    intro P x y h
    induction h with
    | refl hx => exact hx
    | step _ _ _ ih => exact ih
  have hwithin_right : ∀ {P : Fin G.n → Prop} {x y : Fin G.n}, Within G.graph P x y → P y := by
    intro P x y h
    cases h with
    | refl hx => exact hx
    | step _ _ hz => exact hz
  have hwithin_symm : ∀ {P : Fin G.n → Prop} {x y : Fin G.n},
      Within G.graph P x y → Within G.graph P y x := by
    intro P x y h
    induction h with
    | refl hx => exact Within.refl hx
    | step hxy hyz hz ih =>
      exact (Within.step (Within.refl hz) hyz.symm (hwithin_right hxy)).trans ih
  have htouch_z : ∃ a b, a ∈ ({z} : Finset (Fin G.n)) ∧ b ∈ ({p, q} : Finset (Fin G.n)) ∧ G.graph.Adj a b := by
    rcases hzp with h | h
    · exact ⟨z, p, mem_singleton.mpr rfl, by simp, h⟩
    · exact ⟨z, q, mem_singleton.mpr rfl, by simp, h⟩
  have htouch_t_or : (∃ a b, a ∈ ({t} : Finset (Fin G.n)) ∧ b ∈ ({p, q} : Finset (Fin G.n)) ∧ G.graph.Adj a b) ∨ rev' := by
    rcases htr with h | h
    · left
      rcases h with h | h
      · exact ⟨t, p, mem_singleton.mpr rfl, by simp, h⟩
      · exact ⟨t, q, mem_singleton.mpr rfl, by simp, h⟩
    · right
      exact hrev_to h
  have htwo_dispatch : ∀ (X : Finset (Fin G.n)),
      X ⊆ H → X ∩ T = {p, q} →
      (∀ a b : Fin G.n, a ∈ X → b ∈ X → Within G.graph (fun v => v ∈ X) a b) →
      (X = R ∨ (U.image C).card = 3) →
      (U.image (fun u => (D \ (X ∪ L)).filter (fun w => Within G.graph (fun v => v ∈ D \ (X ∪ L)) u w))).card ≤ 2 →
      ((∃ I J : Finset (Fin G.n), I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧ I ∪ J = U ∧
          (∃ g : Fin G.n → Fin 6, proper A g ∧ fixed g ∧ (∀ u : Fin G.n, u ∈ U → g u = if u ∈ I then 0 else 5) ∧
            (rev → ∃ e : Fin G.n → Fin 6, proper A e ∧ merged e ∧ ∀ u : Fin G.n, u ∈ U → e u = if u ∈ I then 0 else 5)) ∧
          ∃ b c : Fin G.n → Fin 6, proper B b ∧ proper B c ∧ (fixed b ∨ (merged b ∧ rev)) ∧ fixed c ∧
            (∀ u : Fin G.n, u ∈ I → b u = 2 ∧ c u ≠ 2) ∧
            (∀ u : Fin G.n, u ∈ J → c u = 3 ∧ b u ≠ b t) ∧
            (∀ u v : Fin G.n, u ∈ J → v ∈ J → b u = b v) ∧
            (∀ u v : Fin G.n, u ∈ I → v ∈ I → c u = c v)) ∨
        ((∀ a : Fin G.n → Fin 6, (∀ u : Fin G.n, u ∈ U → a u ∈ ({0,4,5} : Finset (Fin 6))) →
            ∃ g : Fin G.n → Fin 6, proper A g ∧ fixed g ∧ (∀ u : Fin G.n, u ∈ U → g u = a u) ∧
              (rev → ∃ e : Fin G.n → Fin 6, proper A e ∧ merged e ∧ ∀ u : Fin G.n, u ∈ U → e u = a u)) ∧
          ∃ b c : Fin G.n → Fin 6, ∃ u v : Fin G.n, proper B b ∧ proper B c ∧
            (fixed b ∨ (merged b ∧ rev)) ∧ fixed c ∧ u ∈ U ∧ v ∈ U ∧ b u = 2 ∧ c v = 3)) ∧
        (sees t → ∃ u v : Fin G.n, u ∈ U ∧ v ∈ U ∧ u ≠ v ∧ ¬ G.graph.Adj u z ∧ ¬ G.graph.Adj v t) := by
    intro X hXH hXT hconnX hroute htwo
    let E := fun u : Fin G.n =>
      (D \ (X ∪ L)).filter (fun w => Within G.graph (fun v => v ∈ D \ (X ∪ L)) u w)
    obtain ⟨u, v, huU, hvU, hEne, hUsub, hnuz, hnvt, _, _, a, b, d,
      haB, hbB, hdA, hd_fix, hap, haq, haz, hat, hb_fix, hI, hJ, haJ, hbI, hd_rev⟩ :=
      PaperFour.OrderingTwoBlockPartitionOnActualRoute.ordering_two_block_partition_on_actual_route
        G T A B U R X p q z t l f
        hcrit hA hB hsep hT hnod hTU hdis hUcard hind hpath hRD hLR hRT hLT hconnR
        hXH hXT hconnX htouch_z htouch_t_or hf hfix hfU hfR hfL hroute htwo
    have hu_not_X : ∀ w ∈ U, w ∉ X := by
      intro w hwU hwX
      have hwXT : w ∈ X ∩ T := mem_inter.mpr ⟨hwX, hUT hwU⟩
      rw [hXT] at hwXT
      exact disjoint_left.mp hdis hwU (by simp at hwXT; rcases hwXT with rfl | rfl <;> simp)
    have huEu : u ∈ E u := by
      have huD : u ∈ D \ (X ∪ L) := mem_sdiff.mpr ⟨hUD huU, fun h => by
        rcases mem_union.mp h with hX | hL
        · exact hu_not_X u huU hX
        · exact hu_not_L u huU hL⟩
      exact mem_filter.mpr ⟨huD, Within.refl huD⟩
    have hvEv : v ∈ E v := by
      have hvD : v ∈ D \ (X ∪ L) := mem_sdiff.mpr ⟨hUD hvU, fun h => by
        rcases mem_union.mp h with hX | hL
        · exact hu_not_X v hvU hX
        · exact hu_not_L v hvU hL⟩
      exact mem_filter.mpr ⟨hvD, Within.refl hvD⟩
    let I := U ∩ E u
    let J := U ∩ E v
    have hIne : I.Nonempty := ⟨u, mem_inter.mpr ⟨huU, huEu⟩⟩
    have hJne : J.Nonempty := ⟨v, mem_inter.mpr ⟨hvU, hvEv⟩⟩
    have hIJdis : Disjoint I J := by
      refine disjoint_left.mpr fun w hwI hwJ => ?_
      have h0 : d w = 0 := (hI w hwI).2.2
      have h5 : d w = 5 := (hJ w hwJ).2.2
      exact absurd (h0.symm.trans h5) (by decide)
    have hIJunion : I ∪ J = U := by
      ext w
      simp only [I, J, mem_union, mem_inter]
      constructor
      · rintro (⟨hwU, _⟩ | ⟨hwU, _⟩) <;> exact hwU
      · intro hwU
        rcases mem_union.mp (hUsub hwU) with hEu | hEv
        · exact Or.inl ⟨hwU, hEu⟩
        · exact Or.inr ⟨hwU, hEv⟩
    have hpaintI : ∃ g : Fin G.n → Fin 6, proper A g ∧ fixed g ∧
        (∀ w : Fin G.n, w ∈ U → g w = if w ∈ I then 0 else 5) ∧
        (rev → ∃ e : Fin G.n → Fin 6, proper A e ∧ merged e ∧
          ∀ w : Fin G.n, w ∈ U → e w = if w ∈ I then 0 else 5) := by
      refine ⟨d, hdA, hd_fix, ?_, ?_⟩
      · intro w hwU
        by_cases hwI : w ∈ I
        · simp only [hwI, ↓reduceIte]
          exact (hI w hwI).2.2
        · simp only [hwI, ↓reduceIte]
          have hwJ : w ∈ J := by
            have hwIJ : w ∈ I ∪ J := by rw [hIJunion]; exact hwU
            exact (mem_union.mp hwIJ).resolve_left hwI
          exact (hJ w hwJ).2.2
      · intro hrev
        obtain ⟨e, heA, hep, heq, hez, het, heU⟩ := hd_rev (hrev_to hrev)
        refine ⟨e, heA, ⟨hep, heq, hez, het⟩, fun w hwU => ?_⟩
        rw [heU w hwU]
        by_cases hwI : w ∈ I
        · simp only [hwI, ↓reduceIte]
          exact (hI w hwI).2.2
        · simp only [hwI, ↓reduceIte]
          have hwJ : w ∈ J := by
            have hwIJ : w ∈ I ∪ J := by rw [hIJunion]; exact hwU
            exact (mem_union.mp hwIJ).resolve_left hwI
          exact (hJ w hwJ).2.2
    have hmode_a : fixed a ∨ (merged a ∧ rev) := by
      rcases hat with hat3 | ⟨hat1, hrev'⟩
      · exact Or.inl ⟨hap, haq, haz, hat3⟩
      · exact Or.inr ⟨⟨hap, haq, haz, hat1⟩, hrev_from hrev'⟩
    refine ⟨Or.inl ⟨I, J, hIne, hJne, hIJdis, hIJunion, hpaintI, a, b, haB, hbB, hmode_a, hb_fix,
      ?_, ?_, haJ, hbI⟩, ?_⟩
    · intro w hwI
      exact ⟨(hI w hwI).1, (hI w hwI).2.1⟩
    · intro w hwJ
      exact ⟨(hJ w hwJ).2.1, (hJ w hwJ).1⟩
    · intro _
      refine ⟨u, v, huU, hvU, ?_, ?_, ?_⟩
      · intro huv
        subst huv
        exact hEne rfl
      · intro hadj
        exact hnuz ⟨u, z, huEu, mem_singleton.mpr rfl, hadj⟩
      · intro hadj
        exact hnvt ⟨v, t, hvEv, mem_singleton.mpr rfl, hadj⟩
  by_cases hC3 : (U.image C).card = 3
  · by_cases hsepUniv : ∀ X ⊆ H, p ∈ X → q ∈ X →
        (∀ a b : Fin G.n, a ∈ X → b ∈ X → Within G.graph (fun w => w ∈ X) a b) →
        ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ Within G.graph (fun w => w ∈ D \ (L ∪ X)) u v
    · have hS_prop : ∀ u ∈ U, u ∈ Su u ∧ Su u ⊆ D \ L ∧
          ∀ w ∈ Su u, (f w = 0 ∨ f w = 2 ∨ f w = 3) ∧ Within G.graph (fun a => a ∈ Su u) u w := by
        intro u huU
        refine ⟨hu_in_Su u huU, filter_subset _ _, ?_⟩
        intro w hw
        have hwithin : Within G.graph (fun v => v ∈ D \ L ∧ (f v = 0 ∨ f v = 2 ∨ f v = 3)) u w :=
          (mem_filter.mp hw).2
        refine ⟨(hwithin_right hwithin).2, ?_⟩
        clear hw
        induction hwithin with
        | refl hx =>
          exact Within.refl (mem_filter.mpr ⟨hx.1, Within.refl hx⟩)
        | step hxy hyz hz ih =>
          exact Within.step ih hyz (mem_filter.mpr ⟨hz.1, Within.step hxy hyz hz⟩)
      have hC3_stable : (U.image (fun u => (D \ (L ∪ R)).filter
          (fun w => Within G.graph (fun a => a ∈ D \ (L ∪ R)) u w))).card = 3 := by
        have hLR_comm : L ∪ R = R ∪ L := union_comm L R
        simpa only [hLR_comm] using hC3
      obtain ⟨u1, u2, u3, h12, h13, h23, hUeq⟩ := Finset.card_eq_three.mp hUcard
      let b0 : Fin G.n → Fin 6 := fun w => if w = u1 then 0 else if w = u2 then 4 else 5
      have hb0_u1 : b0 u1 = 0 := by simp [b0]
      have hb0_u2 : b0 u2 = 4 := by simp [b0, h12.symm]
      have hb0_u3 : b0 u3 = 5 := by simp [b0, h13.symm, h23.symm]
      have hb0_inj : Set.InjOn b0 (↑U : Set (Fin G.n)) := by
        intro x hx y hy hxy
        rw [hUeq] at hx hy
        simp only [Finset.mem_coe, mem_insert, mem_singleton] at hx hy
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
        · exact hx.trans hy.symm
        · rw [hx, hy, hb0_u1, hb0_u2] at hxy; exact absurd hxy (by decide)
        · rw [hx, hy, hb0_u1, hb0_u3] at hxy; exact absurd hxy (by decide)
        · rw [hx, hy, hb0_u2, hb0_u1] at hxy; exact absurd hxy (by decide)
        · exact hx.trans hy.symm
        · rw [hx, hy, hb0_u2, hb0_u3] at hxy; exact absurd hxy (by decide)
        · rw [hx, hy, hb0_u3, hb0_u1] at hxy; exact absurd hxy (by decide)
        · rw [hx, hy, hb0_u3, hb0_u2] at hxy; exact absurd hxy (by decide)
        · exact hx.trans hy.symm
      obtain ⟨d, hd_prop, hd_classes, hd_part, _⟩ :=
        PaperFour.StableIntervalEveryFreshPartition.stable_interval_every_fresh_partition
          G D U L R S Su p q z t f
          hpq hUD hUcard (union_subset (union_subset hLD hRD) hSD) hzL htL
          (fun a ha b hb hadj => hf a b ha hb hadj)
          hfU hfix.1 hfix.2.1 hfix.2.2.1 hfL hfR hfS
          (hconnR p q hpR hqR) hconnS hS_prop hC3_stable
          (fun X hXH hpX hqX hconnX u huU v hvU huv =>
            hsepUniv X hXH hpX hqX (fun a b ha hb => hconnX a ha b hb) u huU v hvU huv)
          b0
      have hd_inj : Set.InjOn d (↑U : Set (Fin G.n)) := by
        intro x hx y hy hxy
        exact hb0_inj hx hy ((hd_part x hx y hy).mp hxy)
      have hd_fresh : ∀ u ∈ U, d u ∈ ({0, 4, 5} : Finset (Fin 6)) := by
        intro u huU
        have h1 : d u ≠ 1 := by
          intro h
          have := (hd_classes u (hUD huU) 1 (by simp)).mp h
          rw [hfU u huU] at this
          exact absurd this (by decide)
        have h2 : d u ≠ 2 := by
          intro h
          have := (hd_classes u (hUD huU) 2 (by simp)).mp h
          rw [hfU u huU] at this
          exact absurd this (by decide)
        have h3 : d u ≠ 3 := by
          intro h
          have := (hd_classes u (hUD huU) 3 (by simp)).mp h
          rw [hfU u huU] at this
          exact absurd this (by decide)
        have hlt : (d u).val < 6 := (d u).isLt
        have hv1 : (d u).val ≠ 1 := fun h => h1 (Fin.ext h)
        have hv2 : (d u).val ≠ 2 := fun h => h2 (Fin.ext h)
        have hv3 : (d u).val ≠ 3 := fun h => h3 (Fin.ext h)
        have hcases : (d u).val = 0 ∨ (d u).val = 4 ∨ (d u).val = 5 := by omega
        simp only [mem_insert, mem_singleton]
        rcases hcases with h0 | h4 | h5
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Or.inl (Fin.ext h4))
        · exact Or.inr (Or.inr (Fin.ext h5))
      obtain ⟨hf_all, ⟨b, c, u, v, hbB, hcB, hbp, hbq, hbz, hbt, hc_fix, huU, hvU, hbu, hcv⟩, hsees_t⟩ :=
        PaperFour.OrderingFreshFromMandatoryClasses.ordering_fresh_from_mandatory_classes
          G T A B U R p q z t l f d
          hcrit hA hB hsep hT hnod hTU hdis hUcard hind hpath hRD hLR hRT hLT hconnR
          hzp (htr.imp id hrev_to) hf hfix hfU hfR hfL hC3
          (fun a b ha hb hadj => hd_prop a ha b hb hadj)
          hd_inj hd_fresh hd_classes
      have hmode_b : fixed b ∨ (merged b ∧ rev) := by
        rcases hbt with hbt3 | ⟨hbt1, hrev'⟩
        · exact Or.inl ⟨hbp, hbq, hbz, hbt3⟩
        · exact Or.inr ⟨⟨hbp, hbq, hbz, hbt1⟩, hrev_from hrev'⟩
      refine ⟨Or.inr ⟨?_, b, c, u, v, hbB, hcB, hmode_b, hc_fix, huU, hvU, hbu, hcv⟩, hsees_t⟩
      intro a ha
      obtain ⟨g, hgA, hg_fix, hga, hgrev⟩ := hf_all a ha
      refine ⟨g, hgA, hg_fix, hga, ?_⟩
      intro hrev
      obtain ⟨e, heA, hep, heq, hez, het, hea⟩ := hgrev (hrev_to hrev)
      exact ⟨e, heA, ⟨hep, heq, hez, het⟩, hea⟩
    · push Not at hsepUniv
      obtain ⟨X, hXH, hpX, hqX, hconnX, u, huU, v, hvU, huv, hWuv⟩ := hsepUniv
      have hXT : X ∩ T = {p, q} := by
        ext w
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hwX, hwT⟩
          have hwH := hXH hwX
          have hw_not_L : w ∉ L := fun h => (mem_sdiff.mp hwH).2 (mem_union_left _ h)
          have hw_not_Su : w ∉ U.biUnion Su := fun h => (mem_sdiff.mp hwH).2 (mem_union_right _ h)
          rw [hTU] at hwT
          rcases mem_union.mp hwT with hwU | hwW
          · exfalso
            exact hw_not_Su (mem_biUnion.mpr ⟨w, hwU, hu_in_Su w hwU⟩)
          · simp only [mem_insert, mem_singleton] at hwW
            rcases hwW with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hzL hw_not_L
            · exact absurd htL hw_not_L
        · rintro (rfl | rfl)
          · exact ⟨hpX, hpT⟩
          · exact ⟨hqX, hqT⟩
      let E := fun w : Fin G.n =>
        (D \ (X ∪ L)).filter (fun y => Within G.graph (fun a => a ∈ D \ (X ∪ L)) w y)
      have hWuv' : Within G.graph (fun a => a ∈ D \ (X ∪ L)) u v := by
        simpa only [union_comm X L] using hWuv
      have hEuv : E u = E v := by
        ext y
        simp only [E, mem_filter]
        constructor
        · rintro ⟨hy, huy⟩
          exact ⟨hy, (hwithin_symm hWuv').trans huy⟩
        · rintro ⟨hy, hvy⟩
          exact ⟨hy, hWuv'.trans hvy⟩
      have htwo : (U.image E).card ≤ 2 := by
        have himg : U.image E = (U.erase v).image E := by
          ext S0
          simp only [mem_image, mem_erase]
          constructor
          · rintro ⟨w, hwU, rfl⟩
            by_cases hwv : w = v
            · subst hwv
              exact ⟨u, ⟨huv, huU⟩, hEuv⟩
            · exact ⟨w, ⟨hwv, hwU⟩, rfl⟩
          · rintro ⟨w, ⟨_, hwU⟩, rfl⟩
            exact ⟨w, hwU, rfl⟩
        rw [himg]
        exact card_image_le.trans (by rw [card_erase_of_mem hvU, hUcard])
      exact htwo_dispatch X hXH hXT hconnX (Or.inr hC3) htwo
  · have hRH : R ⊆ H := by
      intro w hwR
      refine mem_sdiff.mpr ⟨hRD hwR, fun h => ?_⟩
      rcases mem_union.mp h with hwL | hwSu
      · exact (mem_sdiff.mp (hLR hwL)).2 hwR
      · obtain ⟨u, _, hwu⟩ := mem_biUnion.mp hwSu
        have hfw := (hwithin_right (mem_filter.mp hwu).2).2
        rcases hfR w hwR with h | h <;> rw [h] at hfw <;>
          rcases hfw with hfw | hfw | hfw <;> exact absurd hfw (by decide)
    have htwo : (U.image C).card ≤ 2 := by
      have hle : (U.image C).card ≤ 3 := card_image_le.trans hUcard.le
      omega
    exact htwo_dispatch R hRH hRT hconnR (Or.inl rfl) htwo

end PaperFour.OrderingAlternativesOnActualRims

#print axioms PaperFour.OrderingAlternativesOnActualRims.ordering_alternatives_on_actual_rims
