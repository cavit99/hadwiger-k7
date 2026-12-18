import PaperFour.SeparatorThreeBlocksOnActualRims
import PaperFour.MarkedPairTwoSparePaths
import PaperFour.OrderingUnlinkedEndsPairRuleFrame
import PaperFour.PairRuleColourableFromSameColourInterchanges
import PaperFour.SwitchOne
import PaperFour.WalkNodup
import PaperFour.Glue

namespace PaperFour.TransferOwnedReplacementForcesRainbow
open C21 C21.Graph Finset
open scoped Classical
theorem transfer_owned_replacement_forces_rainbow : ∀ (G : Graph) (T A B R L : Finset (Fin G.n)) (p q z t u v c : Fin G.n) (f : Fin G.n → Fin 6), let U : Finset (Fin G.n) := {u,v,c}; let V : Finset (Fin G.n) := {t,v,c}; let P : Finset (Fin G.n) := {p,q}; let proper := fun (F : Finset (Fin G.n)) (d : Fin G.n → Fin 6) => ∀ a b : Fin G.n, a ∈ F ∪ T → b ∈ F ∪ T → G.graph.Adj a b → d a ≠ d b; let own := fun (F : Finset (Fin G.n)) => ∃ d : Fin G.n → Fin 6, proper F d ∧ ∀ a b : Fin G.n, a ∈ T → b ∈ T → (d a = d b ↔ a = b ∨ (a ∈ V ∧ b ∈ V) ∨ (a ∈ P ∧ b ∈ P)); let rainbow := fun (F : Finset (Fin G.n)) => ∃ d : Fin G.n → Fin 6, proper F d ∧ ∀ a b : Fin G.n, a ∈ T → b ∈ T → (d a = d b ↔ a = b ∨ (a ∈ V ∧ b ∈ V)); SevenColour.CriticalAt 6 G → KConnected 7 G → A.Nonempty → B.Nonempty → G.Separated A B → (∀ w : Fin G.n, w ∈ T ↔ w ∉ A ∧ w ∉ B) → [p,q,z,t,u,v,c].Nodup → T = {p,q,z,t,u,v,c} → (∀ I : Finset (Fin G.n), I ⊆ T → G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → proper A f → (∀ a : Fin G.n, a ∈ U → f a = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 3 → R ∪ L ⊆ A ∪ T → R ∩ T = P → L ∩ T = {z,t} → (∀ a : Fin G.n, a ∈ R → f a = 1 ∨ f a = 4) → (∀ a : Fin G.n, a ∈ L → f a = 2 ∨ f a = 3) → (∀ a : Fin G.n, a ∈ ({v,c} : Finset (Fin G.n)) → ¬ Within G.graph (fun (w : Fin G.n) => w ∈ (A ∪ T) \ (R ∪ L)) u a) → ((G.graph.Adj p z ∧ G.graph.Adj q u) ∨ (G.graph.Adj p u ∧ G.graph.Adj q z)) → own B → rainbow B ∧ ¬ rainbow A ∧ ¬ own A := by
  intro G T A B R L p q z t u v c f U V P proper own rainbow hcrit hconn hAne hBne hAB hT hnodup hTeq hind hfA hfU hfp hfq hfz hft hRLsub hRT hLT hfR hfL hnoUVC hcross hownB
  have hwithin_mono : ∀ {P1 P2 : Fin G.n → Prop} {a b : Fin G.n},
      (∀ w, P1 w → P2 w) → Within G.graph P1 a b → Within G.graph P2 a b := by
    intro P1 P2 a b hsub hw
    induction hw with
    | refl hx => exact Within.refl (hsub _ hx)
    | step _ hadj hz ih => exact Within.step ih hadj (hsub _ hz)
  have hwithin_trans : ∀ {Q : Fin G.n → Prop} {a b c0 : Fin G.n},
      Within G.graph Q a b → Within G.graph Q b c0 → Within G.graph Q a c0 := by
    intro Q a b c0 hab hbc
    induction hbc with
    | refl _ => exact hab
    | step _ hadj hz ih => exact Within.step ih hadj hz
  have hwithin_symm : ∀ {Q : Fin G.n → Prop} {a b : Fin G.n},
      Within G.graph Q a b → Within G.graph Q b a := by
    intro Q a b hab
    induction hab with
    | refl hx => exact Within.refl hx
    | step hw hadj hz ih =>
      have h1 : Within G.graph Q _ _ := Within.step (Within.refl hz) hadj.symm (by
        cases hw with
        | refl hx => exact hx
        | step _ _ hz0 => exact hz0)
      exact hwithin_trans h1 ih
  have hwalk_of_within : ∀ {Q : Fin G.n → Prop} {a b : Fin G.n},
      Within G.graph Q a b → ∃ w : G.graph.Walk a b, ∀ x ∈ w.support, Q x := by
    intro Q a b hw
    induction hw with
    | refl hx => exact ⟨.nil, by simp [hx]⟩
    | step _ hadj hz ih =>
      rcases ih with ⟨w, hw⟩
      refine ⟨w.concat hadj, ?_⟩
      intro x hx
      rw [SimpleGraph.Walk.support_concat] at hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hw x hx
      · exact hz
  have hwithin_of_walk_support : ∀ {s e : Fin G.n} (w : G.graph.Walk s e),
      ∀ a ∈ w.support.toFinset, Within G.graph (fun x => x ∈ w.support.toFinset) s a := by
    intro s e w
    induction w with
    | nil =>
      intro a ha
      simp only [SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil,
        mem_insert, notMem_empty, or_false] at ha
      subst ha
      exact Within.refl (by simp)
    | @cons s y e hadj w' ih =>
      intro a ha
      have hs : s ∈ (SimpleGraph.Walk.cons hadj w').support.toFinset := by simp
      have hy : y ∈ (SimpleGraph.Walk.cons hadj w').support.toFinset := by simp
      have hsub : ∀ x, x ∈ w'.support.toFinset →
          x ∈ (SimpleGraph.Walk.cons hadj w').support.toFinset := by
        intro x hx
        simp only [SimpleGraph.Walk.support_cons, List.toFinset_cons, mem_insert] at hx ⊢
        right; exact hx
      simp only [SimpleGraph.Walk.support_cons, List.toFinset_cons, mem_insert] at ha
      rcases ha with rfl | ha
      · exact Within.refl hs
      · have hy_a := hwithin_mono hsub (ih a ha)
        exact hwithin_trans (Within.step (Within.refl hs) hadj hy) hy_a
  have hwalk_conn : ∀ {s e : Fin G.n} (w : G.graph.Walk s e),
      ∀ a ∈ w.support.toFinset, ∀ b ∈ w.support.toFinset,
        Within G.graph (fun x => x ∈ w.support.toFinset) a b := by
    intro s e w a ha b hb
    exact hwithin_trans (hwithin_symm (hwithin_of_walk_support w a ha))
      (hwithin_of_walk_support w b hb)
  have hswitch05 : ∀ (F : Finset (Fin G.n)) (g : Fin G.n → Fin 6) (a0 : Fin G.n),
      a0 ∈ F ∪ T → proper F g → g a0 = 0 →
      ∃ g' : Fin G.n → Fin 6, proper F g' ∧ g' a0 = 5 ∧
        ∀ w ∈ F ∪ T, ¬ Within G.graph (fun y => y ∈ F ∪ T ∧ (g y = 0 ∨ g y = 5)) a0 w →
          g' w = g w := by
    intro F g a0 ha0 hg hga0
    by_cases h5 : ∃ b0 ∈ F ∪ T, g b0 = 5
    · rcases h5 with ⟨b0, hb0, hgb0⟩
      have hne : g a0 ≠ g b0 := by rw [hga0, hgb0]; decide
      obtain ⟨g', hg'p, hg'sw, hg'keep⟩ :=
        PaperFour.SwitchOne.switch_one G (F ∪ T) g a0 b0 ha0 hb0 hne (fun x hx y hy => hg x y hx hy)
      refine ⟨g', fun x y hx hy => hg'p x hx y hy, ?_, ?_⟩
      · have hw : Within G.graph (fun y => y ∈ F ∪ T ∧ (g y = g a0 ∨ g y = g b0)) a0 a0 :=
          Within.refl ⟨ha0, Or.inl rfl⟩
        rw [hg'sw a0 ha0 hw, hga0, hgb0]
        decide
      · intro w hw hnot
        apply hg'keep w hw
        intro hw'
        apply hnot
        refine hwithin_mono ?_ hw'
        intro y hy
        exact ⟨hy.1, by rw [← hga0, ← hgb0]; exact hy.2⟩
    · push Not at h5
      refine ⟨fun w => if w = a0 then 5 else g w, ?_, ?_, ?_⟩
      · intro x y hx hy hadj
        have hxy : x ≠ y := G.graph.ne_of_adj hadj
        by_cases hxa : x = a0
        · subst hxa
          have hya : y ≠ x := hxy.symm
          simp [hya]
          exact (h5 y hy).symm
        · by_cases hya : y = a0
          · subst hya
            simp [hxa]
            exact h5 x hx
          · simp [hxa, hya]
            exact hg x y hx hy hadj
      · simp
      · intro w hw hnot
        have hwa : w ≠ a0 := by
          intro hweq
          subst hweq
          exact hnot (Within.refl ⟨ha0, Or.inl hga0⟩)
        simp [hwa]
  have hglue_contra : ∀ (dA dB : Fin G.n → Fin 6),
      proper A dA → proper B dB → (∀ a ∈ T, ∀ b ∈ T, dA a = dA b ↔ dB a = dB b) → False := by
    intro dA dB hdA hdB hpart
    apply hcrit.1
    apply PaperFour.Glue.partition_glue G 6 A B dA dB hAB
    · intro x hx y hy hadj
      have hx' : x ∈ A ∪ T := by
        by_cases hxA : x ∈ A
        · exact mem_union_left T hxA
        · exact mem_union_right A ((hT x).2 ⟨hxA, hx⟩)
      have hy' : y ∈ A ∪ T := by
        by_cases hyA : y ∈ A
        · exact mem_union_left T hyA
        · exact mem_union_right A ((hT y).2 ⟨hyA, hy⟩)
      exact hdA x y hx' hy' hadj
    · intro x hx y hy hadj
      have hx' : x ∈ B ∪ T := by
        by_cases hxB : x ∈ B
        · exact mem_union_left T hxB
        · exact mem_union_right B ((hT x).2 ⟨hx, hxB⟩)
      have hy' : y ∈ B ∪ T := by
        by_cases hyB : y ∈ B
        · exact mem_union_left T hyB
        · exact mem_union_right B ((hT y).2 ⟨hy, hyB⟩)
      exact hdB x y hx' hy' hadj
    · intro x hxA hxB y hyA hyB
      exact hpart x ((hT x).2 ⟨hxA, hxB⟩) y ((hT y).2 ⟨hyA, hyB⟩)
  have hpq : p ≠ q := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.1.1
  have hpz : p ≠ z := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.1.2.1
  have hpt : p ≠ t := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.1.2.2.1
  have hpu : p ≠ u := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.1.2.2.2.1
  have hpv : p ≠ v := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.1.2.2.2.2.1
  have hpc : p ≠ c := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.1.2.2.2.2.2
  have hqz : q ≠ z := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.2.1.1
  have hqt : q ≠ t := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.2.1.2.1
  have hqu : q ≠ u := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.2.1.2.2.1
  have hqv : q ≠ v := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.2.1.2.2.2.1
  have hqc : q ≠ c := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.2.1.2.2.2.2
  have hzt : z ≠ t := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.2.2.1.1
  have hzu : z ≠ u := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.2.2.1.2.1
  have hzv : z ≠ v := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.2.2.1.2.2.1
  have hzc : z ≠ c := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.2.2.1.2.2.2
  have htu : t ≠ u := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.2.2.2.1.1
  have htv : t ≠ v := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.2.2.2.1.2.1
  have htc : t ≠ c := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.2.2.2.1.2.2
  have huv : u ≠ v := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.2.2.2.2.1.1
  have huc : u ≠ c := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.2.2.2.2.1.2
  have hvc : v ≠ c := by
    have := hnodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at this; exact this.2.2.2.2.2.1
  have hrainbowB : rainbow B := by
    by_contra hnot_rainbowB
    rcases hownB with ⟨d, hd_prop, hd_part⟩
    have htT : t ∈ T := by rw [hTeq]; simp
    have hvT : v ∈ T := by rw [hTeq]; simp
    have hcT : c ∈ T := by rw [hTeq]; simp
    have hpT : p ∈ T := by rw [hTeq]; simp
    have hqT : q ∈ T := by rw [hTeq]; simp
    have hzT : z ∈ T := by rw [hTeq]; simp
    have huT : u ∈ T := by rw [hTeq]; simp
    have hc01 : d t ≠ d p := by
      intro heq
      have := (hd_part t p htT hpT).1 heq
      rcases this with h | ⟨_, hpV⟩ | ⟨htP, _⟩
      · exact hpt.symm h
      · simp only [V, mem_insert, mem_singleton] at hpV
        rcases hpV with rfl | rfl | rfl <;> [exact hpt rfl; exact hpv rfl; exact hpc rfl]
      · simp only [P, mem_insert, mem_singleton] at htP
        rcases htP with rfl | rfl <;> [exact hpt rfl; exact hqt rfl]
    have hc02 : d t ≠ d z := by
      intro heq
      have := (hd_part t z htT hzT).1 heq
      rcases this with h | ⟨_, hzV⟩ | ⟨htP, _⟩
      · exact hzt.symm h
      · simp only [V, mem_insert, mem_singleton] at hzV
        rcases hzV with rfl | rfl | rfl <;> [exact hzt rfl; exact hzv rfl; exact hzc rfl]
      · simp only [P, mem_insert, mem_singleton] at htP
        rcases htP with rfl | rfl <;> [exact hpt rfl; exact hqt rfl]
    have hc03 : d t ≠ d u := by
      intro heq
      have := (hd_part t u htT huT).1 heq
      rcases this with h | ⟨_, huV⟩ | ⟨htP, _⟩
      · exact htu h
      · simp only [V, mem_insert, mem_singleton] at huV
        rcases huV with rfl | rfl | rfl <;> [exact htu rfl; exact huv rfl; exact huc rfl]
      · simp only [P, mem_insert, mem_singleton] at htP
        rcases htP with rfl | rfl <;> [exact hpt rfl; exact hqt rfl]
    have hc12 : d p ≠ d z := by
      intro heq
      have := (hd_part p z hpT hzT).1 heq
      rcases this with h | ⟨hpV, _⟩ | ⟨_, hzP⟩
      · exact hpz h
      · simp only [V, mem_insert, mem_singleton] at hpV
        rcases hpV with rfl | rfl | rfl <;> [exact hpt rfl; exact hpv rfl; exact hpc rfl]
      · simp only [P, mem_insert, mem_singleton] at hzP
        rcases hzP with rfl | rfl <;> [exact hpz rfl; exact hqz rfl]
    have hc13 : d p ≠ d u := by
      intro heq
      have := (hd_part p u hpT huT).1 heq
      rcases this with h | ⟨hpV, _⟩ | ⟨_, huP⟩
      · exact hpu h
      · simp only [V, mem_insert, mem_singleton] at hpV
        rcases hpV with rfl | rfl | rfl <;> [exact hpt rfl; exact hpv rfl; exact hpc rfl]
      · simp only [P, mem_insert, mem_singleton] at huP
        rcases huP with rfl | rfl <;> [exact hpu rfl; exact hqu rfl]
    have hc23 : d z ≠ d u := by
      intro heq
      have := (hd_part z u hzT huT).1 heq
      rcases this with h | ⟨hzV, _⟩ | ⟨hzP, _⟩
      · exact hzu h
      · simp only [V, mem_insert, mem_singleton] at hzV
        rcases hzV with rfl | rfl | rfl <;> [exact hzt rfl; exact hzv rfl; exact hzc rfl]
      · simp only [P, mem_insert, mem_singleton] at hzP
        rcases hzP with rfl | rfl <;> [exact hpz rfl; exact hqz rfl]
    let s0 := Equiv.swap (d t) (0 : Fin 6)
    let s1 := Equiv.swap (s0 (d p)) (1 : Fin 6)
    let s2 := Equiv.swap (s1 (s0 (d z))) (2 : Fin 6)
    let s3 := Equiv.swap (s2 (s1 (s0 (d u)))) (3 : Fin 6)
    let d0 : Fin G.n → Fin 6 := fun x => s3 (s2 (s1 (s0 (d x))))
    have hs0_t : s0 (d t) = 0 := Equiv.swap_apply_left _ _
    have hs0_p : s0 (d p) ≠ 0 := by
      rw [← hs0_t]
      exact s0.injective.ne hc01.symm
    have hs0_z : s0 (d z) ≠ 0 := by
      rw [← hs0_t]
      exact s0.injective.ne hc02.symm
    have hs0_u : s0 (d u) ≠ 0 := by
      rw [← hs0_t]
      exact s0.injective.ne hc03.symm
    have hs1_0 : s1 0 = 0 := Equiv.swap_apply_of_ne_of_ne hs0_p.symm (by decide)
    have hs1_p : s1 (s0 (d p)) = 1 := Equiv.swap_apply_left _ _
    have hs1_z : s1 (s0 (d z)) ≠ 0 ∧ s1 (s0 (d z)) ≠ 1 := by
      constructor
      · rw [← hs1_0]; exact s1.injective.ne hs0_z
      · rw [← hs1_p]; exact s1.injective.ne (s0.injective.ne hc12.symm)
    have hs1_u : s1 (s0 (d u)) ≠ 0 ∧ s1 (s0 (d u)) ≠ 1 := by
      constructor
      · rw [← hs1_0]; exact s1.injective.ne hs0_u
      · rw [← hs1_p]; exact s1.injective.ne (s0.injective.ne hc13.symm)
    have hs2_0 : s2 0 = 0 := Equiv.swap_apply_of_ne_of_ne hs1_z.1.symm (by decide)
    have hs2_1 : s2 1 = 1 := Equiv.swap_apply_of_ne_of_ne hs1_z.2.symm (by decide)
    have hs2_z : s2 (s1 (s0 (d z))) = 2 := Equiv.swap_apply_left _ _
    have hs2_u : s2 (s1 (s0 (d u))) ≠ 0 ∧ s2 (s1 (s0 (d u))) ≠ 1 ∧ s2 (s1 (s0 (d u))) ≠ 2 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← hs2_0]; exact s2.injective.ne hs1_u.1
      · rw [← hs2_1]; exact s2.injective.ne hs1_u.2
      · rw [← hs2_z]; exact s2.injective.ne (s1.injective.ne (s0.injective.ne hc23.symm))
    have hs3_0 : s3 0 = 0 := Equiv.swap_apply_of_ne_of_ne hs2_u.1.symm (by decide)
    have hs3_1 : s3 1 = 1 := Equiv.swap_apply_of_ne_of_ne hs2_u.2.1.symm (by decide)
    have hs3_2 : s3 2 = 2 := Equiv.swap_apply_of_ne_of_ne hs2_u.2.2.symm (by decide)
    have hs3_u : s3 (s2 (s1 (s0 (d u)))) = 3 := Equiv.swap_apply_left _ _
    have hd0_inj : ∀ x y, d0 x = d0 y ↔ d x = d y := by
      intro x y
      simp only [d0, s3.injective.eq_iff, s2.injective.eq_iff, s1.injective.eq_iff,
        s0.injective.eq_iff]
    have hd0_prop : proper B d0 := by
      intro x y hx hy hadj
      exact (hd0_inj x y).not.mpr (hd_prop x y hx hy hadj)
    have hd0_t : d0 t = 0 := by simp [d0, hs0_t, hs1_0, hs2_0, hs3_0]
    have htV : t ∈ V := mem_insert_self t {v, c}
    have hvV : v ∈ V := mem_insert.2 (Or.inr (mem_insert_self v {c}))
    have hcV : c ∈ V := mem_insert.2 (Or.inr (mem_insert.2 (Or.inr (mem_singleton_self c))))
    have hd0_v : d0 v = 0 := by
      have : d v = d t := (hd_part v t hvT htT).2 (Or.inr (Or.inl ⟨hvV, htV⟩))
      rw [← hd0_t]
      exact (hd0_inj v t).2 this
    have hd0_c : d0 c = 0 := by
      have : d c = d t := (hd_part c t hcT htT).2 (Or.inr (Or.inl ⟨hcV, htV⟩))
      rw [← hd0_t]
      exact (hd0_inj c t).2 this
    have hd0_V : ∀ w ∈ V, d0 w = 0 := by
      intro w hw
      simp only [V, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hd0_p : d0 p = 1 := by simp [d0, hs1_p, hs2_1, hs3_1]
    have hd0_q : d0 q = 1 := by
      have hqP : q ∈ P := mem_insert.2 (Or.inr (mem_singleton_self q))
      have hpP : p ∈ P := mem_insert_self p {q}
      have : d q = d p := (hd_part q p hqT hpT).2 (Or.inr (Or.inr ⟨hqP, hpP⟩))
      rw [← hd0_p]
      exact (hd0_inj q p).2 this
    have hd0_z : d0 z = 2 := by simp [d0, hs2_z, hs3_2]
    have hd0_u : d0 u = 3 := by simp [d0, hs3_u]
    have hnodup_B : [p, q, z, u].Nodup := by
      simp [hpq, hpz, hpu, hqz, hqu, hzu]
    have hTB : T = V ∪ {p, q, z, u} := by
      ext w
      rw [hTeq]
      simp only [V, mem_union, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) <;> simp
    have hdisj_B : Disjoint V {p, q, z, u} := by
      rw [disjoint_left]
      intro w hwV hwW
      simp only [V, mem_insert, mem_singleton] at hwV
      simp only [mem_insert, mem_singleton] at hwW
      rcases hwV with rfl | rfl | rfl
      · rcases hwW with rfl | rfl | rfl | rfl
        · exact hpt.symm rfl
        · exact hqt.symm rfl
        · exact hzt.symm rfl
        · exact htu rfl
      · rcases hwW with rfl | rfl | rfl | rfl
        · exact hpv.symm rfl
        · exact hqv.symm rfl
        · exact hzv.symm rfl
        · exact huv.symm rfl
      · rcases hwW with rfl | rfl | rfl | rfl
        · exact hpc.symm rfl
        · exact hqc.symm rfl
        · exact hzc.symm rfl
        · exact huc.symm rfl
    have hVcard : V.card = 3 := by
      rw [show V = {t, v, c} from rfl, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hvc]
      · simp [htv, htc]
    have hno_rainbow_form : ¬ ∃ g : Fin G.n → Fin 6,
        (∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, G.graph.Adj x y → g x ≠ g y) ∧
        (∀ w ∈ V, ∀ x ∈ T, g x = g w ↔ x ∈ V) ∧
        Set.InjOn g (↑({p, q, z, u} : Finset (Fin G.n)) : Set (Fin G.n)) := by
      rintro ⟨g, hg_prop, hg_V, hg_inj⟩
      apply hnot_rainbowB
      refine ⟨g, fun a b ha' hb' => hg_prop a ha' b hb', ?_⟩
      intro a b ha hb
      constructor
      · intro heq
        by_cases haV : a ∈ V
        · exact Or.inr ⟨haV, (hg_V a haV b hb).1 heq.symm⟩
        · by_cases hbV : b ∈ V
          · exact Or.inr ⟨(hg_V b hbV a ha).1 heq, hbV⟩
          · have haW : a ∈ ({p, q, z, u} : Finset (Fin G.n)) := by
              rw [hTB] at ha; exact (mem_union.1 ha).resolve_left haV
            have hbW : b ∈ ({p, q, z, u} : Finset (Fin G.n)) := by
              rw [hTB] at hb; exact (mem_union.1 hb).resolve_left hbV
            exact Or.inl (hg_inj haW hbW heq)
      · rintro (rfl | ⟨haV, hbV⟩)
        · rfl
        · exact (hg_V b hbV a ha).2 haV
    have hpaths := PaperFour.MarkedPairTwoSparePaths.marked_pair_two_spare_paths
      G B T V p q z u d0 hnodup_B hTB hdisj_B hVcard (fun x hx y hy => hd0_prop x y hx hy)
      hd0_V hd0_p hd0_q hd0_z hd0_u hno_rainbow_form
    obtain ⟨r_B, hr_path, hr_sub, hr_T, hr_col⟩ := hpaths 4 (by simp)
    obtain ⟨s_B, hs_path, hs_sub, hs_T, hs_col⟩ := hpaths 5 (by simp)
    let R_B := r_B.support.toFinset
    let S_B := s_B.support.toFinset
    have hzp_or_zq : G.graph.Adj z p ∨ G.graph.Adj z q := by
      rcases hcross with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
    have hup_or_uq : G.graph.Adj u p ∨ G.graph.Adj u q := by
      rcases hcross with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inr h2.symm
      · exact Or.inl h1.symm
    have hVp_conn : ∀ w ∈ V, Within G.graph (fun x => x ∈ (B ∪ T) \ {z, u}) w p := by
      rcases hBne with ⟨b0, hb0⟩
      let K := B.filter (fun w => Within G.graph (fun x => x ∈ B) b0 w)
      have hb0K : b0 ∈ K := mem_filter.2 ⟨hb0, Within.refl hb0⟩
      have hK_ne : K.Nonempty := ⟨b0, hb0K⟩
      have hK_sub_B : K ⊆ B := filter_subset _ _
      have hbdK_sub_T : G.boundary K ⊆ T := by
        intro y hy
        simp only [Graph.boundary, vertexBoundary, mem_filter, mem_univ, true_and] at hy
        rcases hy with ⟨hyK, x, hxK, hxy⟩
        have hxB : x ∈ B := hK_sub_B hxK
        have hyB : y ∉ B := by
          intro hyB
          apply hyK
          exact mem_filter.2 ⟨hyB, Within.step (mem_filter.1 hxK).2 hxy hyB⟩
        have hyA : y ∉ A := by
          intro hyA
          exact hAB.2 y hyA x hxB hxy.symm
        exact (hT y).2 ⟨hyA, hyB⟩
      let Y := Finset.univ \ (K ∪ G.boundary K)
      have hA_sub_Y : A ⊆ Y := by
        intro y hyA
        rw [mem_sdiff]
        refine ⟨mem_univ y, ?_⟩
        intro hyU
        rcases mem_union.1 hyU with hyK | hybd
        · exact disjoint_left.1 hAB.1 hyA (hK_sub_B hyK)
        · exact ((hT y).1 (hbdK_sub_T hybd)).1 hyA
      have hY_ne : Y.Nonempty := hAne.mono hA_sub_Y
      have hKY_sep : G.Separated K Y := by
        constructor
        · rw [disjoint_left]
          intro x hxK hxY
          exact (mem_sdiff.1 hxY).2 (mem_union_left _ hxK)
        · intro x hxK y hyY hxy
          have hy_bd : y ∈ G.boundary K := by
            simp only [Graph.boundary, vertexBoundary, mem_filter, mem_univ, true_and]
            exact ⟨fun hyK => (mem_sdiff.1 hyY).2 (mem_union_left _ hyK), x, hxK, hxy⟩
          exact (mem_sdiff.1 hyY).2 (mem_union_right _ hy_bd)
      have h7_le : 7 ≤ (G.boundary K).card := hconn.2 K Y hK_ne hY_ne hKY_sep
      have hT_le : T.card ≤ 7 := by
        rw [hTeq]
        exact (card_insert_le _ _).trans (Nat.succ_le_succ
          ((card_insert_le _ _).trans (Nat.succ_le_succ
            ((card_insert_le _ _).trans (Nat.succ_le_succ
              ((card_insert_le _ _).trans (Nat.succ_le_succ
                ((card_insert_le _ _).trans (Nat.succ_le_succ
                  ((card_insert_le _ _).trans (by simp)))))))))))
      have hbdK_eq_T : G.boundary K = T :=
        eq_of_subset_of_card_le hbdK_sub_T (le_trans hT_le h7_le)
      have hK_adj_T : ∀ w ∈ T, ∃ b ∈ K, G.graph.Adj b w := by
        intro w hwT
        rw [← hbdK_eq_T] at hwT
        simp only [Graph.boundary, vertexBoundary, mem_filter, mem_univ, true_and] at hwT
        exact hwT.2
      intro w hwV
      have hwT : w ∈ T := by
        simp only [V, mem_insert, mem_singleton] at hwV
        rcases hwV with rfl | rfl | rfl <;> assumption
      have hw_nzu : w ∉ ({z, u} : Finset (Fin G.n)) := by
        simp only [V, mem_insert, mem_singleton] at hwV
        simp only [mem_insert, mem_singleton]
        rcases hwV with rfl | rfl | rfl
        · rintro (rfl | rfl) <;> [exact hzt rfl; exact htu rfl]
        · rintro (rfl | rfl) <;> [exact hzv rfl; exact huv rfl]
        · rintro (rfl | rfl) <;> [exact hzc rfl; exact huc rfl]
      have hp_nzu : p ∉ ({z, u} : Finset (Fin G.n)) := by
        simp [hpz, hpu]
      have hB_sub : ∀ x, x ∈ B → x ∈ (B ∪ T) \ {z, u} := by
        intro x hxB
        rw [mem_sdiff]
        refine ⟨mem_union_left T hxB, ?_⟩
        intro hxzu
        simp only [mem_insert, mem_singleton] at hxzu
        rcases hxzu with hxz | hxu
        · rw [hxz] at hxB; exact ((hT z).1 hzT).2 hxB
        · rw [hxu] at hxB; exact ((hT u).1 huT).2 hxB
      obtain ⟨bw, hbwK, hbw_adj⟩ := hK_adj_T w hwT
      obtain ⟨bp, hbpK, hbp_adj⟩ := hK_adj_T p hpT
      have hbw_bp : Within G.graph (fun x => x ∈ (B ∪ T) \ {z, u}) bw bp := by
        apply hwithin_mono hB_sub
        exact hwithin_trans (hwithin_symm (mem_filter.1 hbwK).2) (mem_filter.1 hbpK).2
      have hw_in : w ∈ (B ∪ T) \ {z, u} := mem_sdiff.2 ⟨mem_union_right B hwT, hw_nzu⟩
      have hp_in : p ∈ (B ∪ T) \ {z, u} := mem_sdiff.2 ⟨mem_union_right B hpT, hp_nzu⟩
      have hbw_in : bw ∈ (B ∪ T) \ {z, u} := hB_sub bw (hK_sub_B hbwK)
      have hw_bw : Within G.graph (fun x => x ∈ (B ∪ T) \ {z, u}) w bw :=
        Within.step (Within.refl hw_in) hbw_adj.symm hbw_in
      exact hwithin_trans (hwithin_trans hw_bw hbw_bp) (Within.step (Within.refl (hB_sub bp (hK_sub_B hbpK))) hbp_adj hp_in)
    by_cases hlink23 : Within G.graph (fun w => w ∈ B ∪ T ∧ (d0 w = 2 ∨ d0 w = 3)) z u
    · obtain ⟨w_zu, hw_zu_mem⟩ := hwalk_of_within hlink23
      let l_B : G.graph.Walk z u := w_zu.toPath
      let L_B : Finset (Fin G.n) := l_B.support.toFinset
      have hlB_path : l_B.IsPath := w_zu.toPath.isPath
      have hlB_mem : ∀ x ∈ L_B, x ∈ B ∪ T ∧ (d0 x = 2 ∨ d0 x = 3) := by
        intro x hx
        have hx' : x ∈ w_zu.support :=
          SimpleGraph.Walk.support_toPath_subset_support w_zu (List.mem_toFinset.1 hx)
        exact hw_zu_mem x hx'
      have hRB_sub : R_B ⊆ B ∪ T := hr_sub
      have hLB_sub : L_B ⊆ (B ∪ T) \ R_B := by
        intro x hx
        rw [mem_sdiff]
        refine ⟨(hlB_mem x hx).1, ?_⟩
        intro hxR
        rcases (hlB_mem x hx).2 with hx2 | hx3 <;> rcases hr_col x hxR with hx1 | hx4 <;> omega
      have hLB_T : L_B ∩ T = {z, u} := by
        ext x
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hxL, hxT⟩
          rcases (hlB_mem x hxL).2 with hx2 | hx3
          · rw [hTeq] at hxT
            simp only [mem_insert, mem_singleton] at hxT
            rcases hxT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [hd0_p] at hx2; omega
            · rw [hd0_q] at hx2; omega
            · left; rfl
            · rw [hd0_t] at hx2; omega
            · right; rfl
            · rw [hd0_v] at hx2; omega
            · rw [hd0_c] at hx2; omega
          · rw [hTeq] at hxT
            simp only [mem_insert, mem_singleton] at hxT
            rcases hxT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [hd0_p] at hx3; omega
            · rw [hd0_q] at hx3; omega
            · left; rfl
            · rw [hd0_t] at hx3; omega
            · right; rfl
            · rw [hd0_v] at hx3; omega
            · rw [hd0_c] at hx3; omega
        · rintro (rfl | rfl)
          · exact ⟨List.mem_toFinset.2 (SimpleGraph.Walk.start_mem_support _), hzT⟩
          · exact ⟨List.mem_toFinset.2 (SimpleGraph.Walk.end_mem_support _), huT⟩
      have hRB_conn : ∀ a ∈ R_B, ∀ b ∈ R_B, Within G.graph (fun w => w ∈ R_B) a b :=
        hwalk_conn r_B
      have hsep_BA : G.Separated B A := ⟨hAB.1.symm, fun b hb a ha hba => hAB.2 a ha b hb hba.symm⟩
      have hTB_swap : ∀ w : Fin G.n, w ∈ T ↔ w ∉ B ∧ w ∉ A := fun w => by
        rw [hT w, and_comm]
      have hsep3 := PaperFour.SeparatorThreeBlocksOnActualRims.separator_three_blocks_on_actual_rims
        G T B A V R_B p q z u l_B d0 hcrit hBne hAne hsep_BA hTB_swap
        hnodup_B hTB hdisj_B hVcard hind hlB_path hRB_sub hLB_sub hr_T hLB_T
        (fun a b ha hb => hRB_conn a ha b hb)
        hzp_or_zq hup_or_uq hd0_prop hd0_V hd0_p hd0_q hd0_z hd0_u hr_col (fun x hx => (hlB_mem x hx).2)
      have hno_tv : ¬ Within G.graph (fun w => w ∈ (B ∪ T) \ (R_B ∪ L_B)) t v :=
        hsep3 t v htV hvV htv
      have hno_tc : ¬ Within G.graph (fun w => w ∈ (B ∪ T) \ (R_B ∪ L_B)) t c :=
        hsep3 t c htV hcV htc
      have huU : u ∈ U := mem_insert_self u {v, c}
      have hvU : v ∈ U := mem_insert.2 (Or.inr (mem_insert_self v {c}))
      have hcU : c ∈ U := mem_insert.2 (Or.inr (mem_insert.2 (Or.inr (mem_singleton_self c))))
      obtain ⟨gA, hgA_prop, hgA_u, hgA_keep⟩ := hswitch05 A f u (mem_union_right A huT) hfA (hfU u huU)
      obtain ⟨gB, hgB_prop, hgB_t, hgB_keep⟩ := hswitch05 B d0 t (mem_union_right B htT) hd0_prop hd0_t
      have hgA_p : gA p = 1 := by
        rw [hgA_keep p (mem_union_right A hpT) ?_, hfp]
        intro hw
        have hp_col : f p = 0 ∨ f p = 5 := by
          cases hw with
          | refl h => exact h.2
          | step _ _ h => exact h.2
        rw [hfp] at hp_col; omega
      have hgA_q : gA q = 1 := by
        rw [hgA_keep q (mem_union_right A hqT) ?_, hfq]
        intro hw
        have hq_col : f q = 0 ∨ f q = 5 := by
          cases hw with
          | refl h => exact h.2
          | step _ _ h => exact h.2
        rw [hfq] at hq_col; omega
      have hgA_z : gA z = 2 := by
        rw [hgA_keep z (mem_union_right A hzT) ?_, hfz]
        intro hw
        have hz_col : f z = 0 ∨ f z = 5 := by
          cases hw with
          | refl h => exact h.2
          | step _ _ h => exact h.2
        rw [hfz] at hz_col; omega
      have hgA_t : gA t = 3 := by
        rw [hgA_keep t (mem_union_right A htT) ?_, hft]
        intro hw
        have ht_col : f t = 0 ∨ f t = 5 := by
          cases hw with
          | refl h => exact h.2
          | step _ _ h => exact h.2
        rw [hft] at ht_col; omega
      have hA_sub_diff : ∀ w, w ∈ A ∪ T ∧ (f w = 0 ∨ f w = 5) → w ∈ (A ∪ T) \ (R ∪ L) := by
        intro w ⟨hwAT, hcol⟩
        rw [mem_sdiff]
        refine ⟨hwAT, ?_⟩
        intro hwRL
        rcases mem_union.1 hwRL with hwR | hwL
        · rcases hfR w hwR with h1 | h4 <;> rcases hcol with h0 | h5 <;> omega
        · rcases hfL w hwL with h2 | h3 <;> rcases hcol with h0 | h5 <;> omega
      have hgA_v : gA v = 0 := by
        rw [hgA_keep v (mem_union_right A hvT) ?_, hfU v hvU]
        intro hw
        exact hnoUVC v (mem_insert_self v {c}) (hwithin_mono hA_sub_diff hw)
      have hgA_c : gA c = 0 := by
        rw [hgA_keep c (mem_union_right A hcT) ?_, hfU c hcU]
        intro hw
        exact hnoUVC c (mem_insert.2 (Or.inr (mem_singleton_self c))) (hwithin_mono hA_sub_diff hw)
      have hgB_p : gB p = 1 := by
        rw [hgB_keep p (mem_union_right B hpT) ?_, hd0_p]
        intro hw
        have hp_col : d0 p = 0 ∨ d0 p = 5 := by
          cases hw with
          | refl h => exact h.2
          | step _ _ h => exact h.2
        rw [hd0_p] at hp_col; omega
      have hgB_q : gB q = 1 := by
        rw [hgB_keep q (mem_union_right B hqT) ?_, hd0_q]
        intro hw
        have hq_col : d0 q = 0 ∨ d0 q = 5 := by
          cases hw with
          | refl h => exact h.2
          | step _ _ h => exact h.2
        rw [hd0_q] at hq_col; omega
      have hgB_z : gB z = 2 := by
        rw [hgB_keep z (mem_union_right B hzT) ?_, hd0_z]
        intro hw
        have hz_col : d0 z = 0 ∨ d0 z = 5 := by
          cases hw with
          | refl h => exact h.2
          | step _ _ h => exact h.2
        rw [hd0_z] at hz_col; omega
      have hgB_u : gB u = 3 := by
        rw [hgB_keep u (mem_union_right B huT) ?_, hd0_u]
        intro hw
        have hu_col : d0 u = 0 ∨ d0 u = 5 := by
          cases hw with
          | refl h => exact h.2
          | step _ _ h => exact h.2
        rw [hd0_u] at hu_col; omega
      have hB_sub_diff : ∀ w, w ∈ B ∪ T ∧ (d0 w = 0 ∨ d0 w = 5) → w ∈ (B ∪ T) \ (R_B ∪ L_B) := by
        intro w ⟨hwBT, hcol⟩
        rw [mem_sdiff]
        refine ⟨hwBT, ?_⟩
        intro hwRL
        rcases mem_union.1 hwRL with hwR | hwL
        · rcases hr_col w hwR with h1 | h4 <;> rcases hcol with h0 | h5 <;> omega
        · rcases (hlB_mem w hwL).2 with h2 | h3 <;> rcases hcol with h0 | h5 <;> omega
      have hgB_v : gB v = 0 := by
        rw [hgB_keep v (mem_union_right B hvT) ?_, hd0_v]
        intro hw
        exact hno_tv (hwithin_mono hB_sub_diff hw)
      have hgB_c : gB c = 0 := by
        rw [hgB_keep c (mem_union_right B hcT) ?_, hd0_c]
        intro hw
        exact hno_tc (hwithin_mono hB_sub_diff hw)
      let gB' : Fin G.n → Fin 6 := fun w => Equiv.swap (3 : Fin 6) (5 : Fin 6) (gB w)
      have hgB'_prop : proper B gB' := by
        intro x y hx hy hadj
        exact (Equiv.swap (3 : Fin 6) (5 : Fin 6)).injective.ne (hgB_prop x y hx hy hadj)
      have hgA_eq_gB' : ∀ w ∈ T, gA w = gB' w := by
        intro w hwT
        rw [hTeq] at hwT
        simp only [mem_insert, mem_singleton] at hwT
        rcases hwT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [gB', hgA_p, hgB_p]; decide
        · simp only [gB', hgA_q, hgB_q]; decide
        · simp only [gB', hgA_z, hgB_z]; decide
        · simp only [gB', hgA_t, hgB_t]; decide
        · simp only [gB', hgA_u, hgB_u]; decide
        · simp only [gB', hgA_v, hgB_v]; decide
        · simp only [gB', hgA_c, hgB_c]; decide
      exact hglue_contra gA gB' hgA_prop hgB'_prop (fun a ha b hb => by
        rw [hgA_eq_gB' a ha, hgA_eq_gB' b hb])
    · have hinterchange := PaperFour.OrderingUnlinkedEndsPairRuleFrame.ordering_unlinked_ends_pair_rule_frame
        G B T V p q z u d0 hnodup_B hTB hdisj_B (fun x hx y hy => hd0_prop x y hx hy)
        hd0_V hd0_p hd0_q hd0_z hd0_u hzp_or_zq (Or.inl hup_or_uq) hlink23
      have hsep_BA : G.Separated B A := ⟨hAB.1.symm, fun b hb a ha hba => hAB.2 a ha b hb hba.symm⟩
      have hTB_swap : ∀ w : Fin G.n, w ∈ T ↔ w ∉ B ∧ w ∉ A := fun w => by
        rw [hT w, and_comm]
      have hRS_sub : R_B ∪ S_B ⊆ B ∪ T := union_subset hr_sub hs_sub
      have hRB_conn : ∀ a ∈ R_B, ∀ b ∈ R_B, Within G.graph (fun w => w ∈ R_B) a b :=
        hwalk_conn r_B
      have hSB_pq : Within G.graph (fun w => w ∈ S_B) p q :=
        hwithin_of_walk_support s_B q (List.mem_toFinset.2 (SimpleGraph.Walk.end_mem_support _))
      have hcol6 := PaperFour.PairRuleColourableFromSameColourInterchanges.pair_rule_colourable_from_same_colour_interchanges
        G T B A V R_B S_B p q z u d0 hcrit hsep_BA hTB_swap hBne hnodup_B hTB hdisj_B hVcard hind
        (fun x hx y hy => hd0_prop x y hx hy) hd0_V hd0_p hd0_q hd0_z hd0_u
        hRS_sub hr_T hRB_conn hSB_pq hr_col hs_col hVp_conn hinterchange
      exact hcrit.1 hcol6
  refine ⟨hrainbowB, ?_, ?_⟩
  · intro hrainbowA
    rcases hrainbowA with ⟨dA, hdA_prop, hdA_part⟩
    rcases hrainbowB with ⟨dB, hdB_prop, hdB_part⟩
    exact hglue_contra dA dB hdA_prop hdB_prop (fun a ha b hb => by
      rw [hdA_part a b ha hb, hdB_part a b ha hb])
  · intro hownA
    rcases hownA with ⟨dA, hdA_prop, hdA_part⟩
    rcases hownB with ⟨dB, hdB_prop, hdB_part⟩
    exact hglue_contra dA dB hdA_prop hdB_prop (fun a ha b hb => by
      rw [hdA_part a b ha hb, hdB_part a b ha hb])

end PaperFour.TransferOwnedReplacementForcesRainbow

#print axioms PaperFour.TransferOwnedReplacementForcesRainbow.transfer_owned_replacement_forces_rainbow
