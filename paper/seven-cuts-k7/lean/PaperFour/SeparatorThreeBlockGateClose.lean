import PaperFour.FixedContract
import PaperFour.Glue
import PaperFour.IntervalSide
import PaperFour.ReachBlock
import PaperFour.Palette

namespace PaperFour.SeparatorThreeBlockGateClose
open C21 C21.Graph Finset
open scoped Classical
private theorem repaint_gate_blocks
    (G : Graph) (D U : Finset (Fin G.n))
    (C : Fin G.n → Finset (Fin G.n)) (f b : Fin G.n → Fin 6)
    (hf : ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → f x ≠ f y)
    (hC : ∀ a ∈ U, C a ⊆ D)
    (hsep : ∀ a ∈ U, ∀ a' ∈ U, a ≠ a' → G.Separated (C a) (C a'))
    (hboundary : ∀ a ∈ U, ∀ x ∈ C a, ∀ y ∈ D, y ∉ C a →
      G.graph.Adj x y → f y ≠ 0 ∧ f y ≠ b a) :
    ∃ g : Fin G.n → Fin 6,
      (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ a ∈ U, ∀ x ∈ C a, g x = (Equiv.swap 0 (b a)) (f x)) ∧
      ∀ x, (∀ a ∈ U, x ∉ C a) → g x = f x := by
  classical
  let g (x : Fin G.n) : Fin 6 :=
    if h : ∃ a ∈ U, x ∈ C a then (Equiv.swap 0 (b h.choose)) (f x) else f x
  have hin : ∀ a ∈ U, ∀ x ∈ C a, g x = (Equiv.swap 0 (b a)) (f x) := by
    intro a ha x hx
    have hm : ∃ a' ∈ U, x ∈ C a' := ⟨a, ha, hx⟩
    have he : hm.choose = a := by
      by_contra hn
      exact Finset.disjoint_left.mp (hsep _ hm.choose_spec.1 a ha hn).1
        hm.choose_spec.2 hx
    simp only [g, dite_eq_left hm, he]
  have hout : ∀ x, (∀ a ∈ U, x ∉ C a) → g x = f x := by
    intro x hx
    have hn : ¬ ∃ a ∈ U, x ∈ C a := by
      rintro ⟨a, ha, hxa⟩
      exact hx a ha hxa
    simp only [g, dite_eq_right hn]
  have hfrom : ∀ a ∈ U, ∀ x ∈ C a, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y := by
    intro a ha x hx y hy e
    have hne := hf x (hC a ha hx) y hy e
    by_cases hya : y ∈ C a
    · rw [hin a ha x hx, hin a ha y hya]
      exact fun he => hne ((Equiv.swap 0 (b a)).injective he)
    · have hyout : ∀ a' ∈ U, y ∉ C a' := by
        intro a' ha' hy'
        by_cases haa' : a = a'
        · exact hya (haa'.symm ▸ hy')
        · exact (hsep a ha a' ha' haa').2 x hx y hy' e
      rw [hin a ha x hx, hout y hyout]
      have heq := Equiv.swap_apply_of_ne_of_ne
        (hboundary a ha x hx y hy hya e).1 (hboundary a ha x hx y hy hya e).2
      exact fun he => hne ((Equiv.swap 0 (b a)).injective (he.trans heq.symm))
  refine ⟨g, ?_, hin, hout⟩
  intro x hx y hy e
  by_cases hxm : ∃ a ∈ U, x ∈ C a
  · obtain ⟨a, ha, hxa⟩ := hxm
    exact hfrom a ha x hxa y hy e
  · by_cases hym : ∃ a ∈ U, y ∈ C a
    · obtain ⟨a, ha, hya⟩ := hym
      exact (hfrom a ha y hya x hx e.symm).symm
    · rw [hout x (fun a ha h => hxm ⟨a, ha, h⟩),
        hout y (fun a ha h => hym ⟨a, ha, h⟩)]
      exact hf x hx y hy e

private theorem within_symm {V : Type*} {G : SimpleGraph V} {P : V → Prop} {a b : V}
    (h : Within G P a b) : Within G P b a := by
  induction h with
  | refl hp => exact Within.refl hp
  | @step y z hxy hadj hz ih =>
    have hy : P y := by
      clear hadj hz ih
      induction hxy with
      | refl hp => exact hp
      | step _ _ hz' _ => exact hz'
    exact Within.trans (Within.step (Within.refl hz) hadj.symm hy) ih

private theorem path_minus_last_reach {G : Graph} {z t : Fin G.n}
    (l : G.graph.Walk z t) (hl : l.IsPath) (hne : z ≠ t) :
    (∀ x ∈ l.support.toFinset \ {t},
      Within G.graph (fun y => y ∈ l.support.toFinset \ {t}) z x) ∧
    (∃ y ∈ l.support.toFinset \ {t}, G.graph.Adj y t) := by
  induction l with
  | nil => exact (hne rfl).elim
  | @cons a b c hadj l' ih =>
    by_cases hbc : b = c
    · subst hbc
      have hl' : l' = SimpleGraph.Walk.nil := by
        cases l' with
        | nil => rfl
        | cons hadj' l'' =>
          exfalso
          have hnodup := hl.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
          have : b ∈ (SimpleGraph.Walk.cons hadj' l'').support :=
            SimpleGraph.Walk.end_mem_support _
          exact hnodup.2.1 (by simp [this])
      subst hl'
      refine ⟨?_, a, ?_, hadj⟩
      · intro x hx
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_sdiff, mem_insert,
          mem_singleton, not_or] at hx
        rcases hx with ⟨rfl | rfl, hxt⟩
        · exact Within.refl (by simp [hne])
        · exact (hxt rfl).elim
      · simp [hne]
    · have hl' : l'.IsPath := hl.of_cons
      obtain ⟨hreach, y, hy, hyt⟩ := ih hl' hbc
      have hsub : l'.support.toFinset \ {c} ⊆
          (SimpleGraph.Walk.cons hadj l').support.toFinset \ {c} := by
        intro v hv
        simp only [SimpleGraph.Walk.support_cons, List.toFinset_cons, mem_sdiff,
          mem_insert, mem_singleton] at hv ⊢
        exact ⟨Or.inr hv.1, hv.2⟩
      have ha_in : a ∈ (SimpleGraph.Walk.cons hadj l').support.toFinset \ {c} := by
        simp [hne]
      have hb_in : b ∈ (SimpleGraph.Walk.cons hadj l').support.toFinset \ {c} :=
        hsub (by simp [hbc, SimpleGraph.Walk.start_mem_support])
      refine ⟨?_, y, hsub hy, hyt⟩
      intro x hx
      simp only [SimpleGraph.Walk.support_cons, List.toFinset_cons, mem_sdiff,
        mem_insert, mem_singleton] at hx
      rcases hx with ⟨rfl | hx', hxt⟩
      · exact Within.refl ha_in
      · exact Within.trans (Within.step (Within.refl ha_in) hadj hb_in)
          (Within.mono (fun v hv => hsub hv) (hreach x (mem_sdiff.mpr ⟨hx', by simp [hxt]⟩)))

private theorem exists_perm_three (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ σ : Equiv.Perm (Fin 6), σ a = 1 ∧ σ b = 2 ∧ σ c = 3 := by
  let s1 := Equiv.swap a 1
  let s2 := Equiv.swap (s1 b) 2
  let s3 := Equiv.swap (s2 (s1 c)) 3
  refine ⟨s1.trans (s2.trans s3), ?_, ?_, ?_⟩
  · have h1 : s1 a = 1 := Equiv.swap_apply_left a 1
    have hb1 : s1 b ≠ 1 := fun h => hab (s1.injective (h1.trans h.symm))
    have hc1 : s1 c ≠ 1 := fun h => hac (s1.injective (h1.trans h.symm))
    have h2 : s2 1 = 1 := Equiv.swap_apply_of_ne_of_ne hb1.symm (by decide)
    have hs21c_ne1 : s2 (s1 c) ≠ 1 := fun h => hc1 (s2.injective (h.trans h2.symm))
    have h3 : s3 1 = 1 := Equiv.swap_apply_of_ne_of_ne hs21c_ne1.symm (by decide)
    simp [Equiv.trans_apply, h1, h2, h3]
  · have h1 : s1 a = 1 := Equiv.swap_apply_left a 1
    have hb1 : s1 b ≠ 1 := fun h => hab (s1.injective (h1.trans h.symm))
    have hc1 : s1 c ≠ 1 := fun h => hac (s1.injective (h1.trans h.symm))
    have h2 : s2 (s1 b) = 2 := Equiv.swap_apply_left (s1 b) 2
    have hc2 : s2 (s1 c) ≠ 2 := fun h => hbc (s1.injective (s2.injective (h2.trans h.symm)))
    have h3 : s3 2 = 2 := Equiv.swap_apply_of_ne_of_ne hc2.symm (by decide)
    simp [Equiv.trans_apply, h2, h3]
  · exact Equiv.swap_apply_left (s2 (s1 c)) 3

private theorem exists_perm_fresh_two (x y : Fin 6)
    (hx : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 3) (hy : y ≠ 1 ∧ y ≠ 2 ∧ y ≠ 3) :
    ∃ σ : Equiv.Perm (Fin 6), σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3 ∧
      (σ x = 0 ∨ σ x = 5) ∧ (σ y = 0 ∨ σ y = 5) := by
  fin_cases x <;> fin_cases y <;> simp at hx hy <;>
    first
    | exact ⟨Equiv.refl _, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl⟩
    | exact ⟨Equiv.refl _, rfl, rfl, rfl, Or.inl rfl, Or.inr rfl⟩
    | exact ⟨Equiv.refl _, rfl, rfl, rfl, Or.inr rfl, Or.inl rfl⟩
    | exact ⟨Equiv.refl _, rfl, rfl, rfl, Or.inr rfl, Or.inr rfl⟩
    | exact ⟨Equiv.swap 4 0, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨Equiv.swap 4 5, by decide, by decide, by decide, by decide, by decide⟩

private theorem exists_perm_fresh_c5 (c_col : Fin 6)
    (hc : c_col ≠ 1 ∧ c_col ≠ 2 ∧ c_col ≠ 3) (u_col : Fin 6) (hu : u_col ≠ 3) :
    ∃ σ : Equiv.Perm (Fin 6), σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3 ∧
      σ c_col = 5 ∧ (σ u_col = 0 ∨ σ u_col = 1 ∨ σ u_col = 2 ∨ σ u_col = 5) := by
  fin_cases c_col <;> fin_cases u_col <;> simp at hc hu <;>
    first
    | exact ⟨Equiv.refl _, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨Equiv.swap 4 0, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨Equiv.swap 0 5, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨Equiv.swap 4 5, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨(Equiv.swap 4 0).trans (Equiv.swap 0 5), by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨(Equiv.swap 0 4).trans (Equiv.swap 4 5), by decide, by decide, by decide, by decide, by decide⟩

private theorem fin6_eq_one_or_two (x : Fin 6) (hf : ¬ (x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 3)) (h3 : x ≠ 3) : x = 1 ∨ x = 2 := by
  fin_cases x <;> simp_all

theorem separator_three_block_gate_close : ∀ (G : Graph) (T A B R K : Finset (Fin G.n)) (p q z t u v c w : Fin G.n) (C : Fin G.n → Finset (Fin G.n)) (l : G.graph.Walk z t) (f : Fin G.n → Fin 6), let D := A ∪ T; let L := l.support.toFinset; let U : Finset (Fin G.n) := {u,v,c}; let conn := fun (X : Finset (Fin G.n)) => ∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun x => x ∈ X) a b; let touch := fun (X Y : Finset (Fin G.n)) => ∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b; let proper := fun (g : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b; let fixed := fun (g : Fin G.n → Fin 6) => g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ g t = 3; let fresh := fun (i : Fin 6) => i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → [p,q,z,t,u,v,c].Nodup → T = {p,q,z,t,u,v,c} → l.IsPath → R ⊆ D → L ⊆ D \ R → R ∩ T = {p,q} → L ∩ T = {z,t} → conn R → (∀ a ∈ U, C a ∩ T = {a} ∧ C a ⊆ D \ (R ∪ L) ∧ conn (C a) ∧ (∀ x ∈ C a, ∀ y ∈ D, y ∉ C a → G.graph.Adj x y → y ∈ R ∪ L)) → (∀ a ∈ U, ∀ b ∈ U, a ≠ b → G.Separated (C a) (C b)) → proper f → fixed f → (∀ a ∈ U, f a = 0) → (∀ x ∈ R, f x = 1 ∨ f x = 4) → (∀ x ∈ L, f x = 2 ∨ f x = 3) → touch {z} {p,q} → touch {t} {p,q} → G.graph.Adj u t → G.graph.Adj v z → G.graph.Adj c z → G.graph.Adj c t → w ∈ L → f w = 2 → K ⊆ C c → (∀ x ∈ K, f x = 0 ∨ f x = 1) → (K.Nonempty → touch K R) → ¬ Within G.graph (fun x => x ∈ D ∧ x ∉ R ∧ x ∉ insert c K ∧ x ≠ w) v t → (∀ b : Fin G.n → Fin 6, (∀ a ∈ U, fresh (b a)) → ∃ g : Fin G.n → Fin 6, proper g ∧ fixed g ∧ ∀ a ∈ U, g a = b a) → False := by
  intro G T A B R K p q z t u v c w C l f D L U conn touch proper fixed fresh
    hcrit hsep hT hnodup hTset hlpath hR_sub hL_sub hRT hLT hRconn hC hCsep
    hf hffix hfU hfR hfL htouchz htoucht hut hvz hcz hct hwL hfw hK_sub hfK hKR
    hno_path hall_fresh
  classical
  -- Unpack nodup for T
  have hpq : p ≠ q := by intro h; simp [h] at hnodup
  have hpz : p ≠ z := by intro h; simp [h] at hnodup
  have hpt : p ≠ t := by intro h; simp [h] at hnodup
  have hpu : p ≠ u := by intro h; simp [h] at hnodup
  have hpv : p ≠ v := by intro h; simp [h] at hnodup
  have hpc : p ≠ c := by intro h; simp [h] at hnodup
  have hqz : q ≠ z := by intro h; simp [h] at hnodup
  have hqt : q ≠ t := by intro h; simp [h] at hnodup
  have hqu : q ≠ u := by intro h; simp [h] at hnodup
  have hqv : q ≠ v := by intro h; simp [h] at hnodup
  have hqc : q ≠ c := by intro h; simp [h] at hnodup
  have hzt : z ≠ t := by intro h; simp [h] at hnodup
  have hzu : z ≠ u := by intro h; simp [h] at hnodup
  have hzv : z ≠ v := by intro h; simp [h] at hnodup
  have hzc : z ≠ c := by intro h; simp [h] at hnodup
  have htu : t ≠ u := by intro h; simp [h] at hnodup
  have htv : t ≠ v := by intro h; simp [h] at hnodup
  have htc : t ≠ c := by intro h; simp [h] at hnodup
  have huv : u ≠ v := by intro h; simp [h] at hnodup
  have huc : u ≠ c := by intro h; simp [h] at hnodup
  have hvc : v ≠ c := by intro h; simp [h] at hnodup
  -- Membership of T elements
  have hpT : p ∈ T := by rw [hTset]; simp
  have hqT : q ∈ T := by rw [hTset]; simp
  have hzT : z ∈ T := by rw [hTset]; simp
  have htT : t ∈ T := by rw [hTset]; simp
  have huT : u ∈ T := by rw [hTset]; simp
  have hvT : v ∈ T := by rw [hTset]; simp
  have hcT : c ∈ T := by rw [hTset]; simp
  have hpR : p ∈ R := (Finset.mem_inter.mp ((Finset.ext_iff.mp hRT p).mpr (by simp))).1
  have hqR : q ∈ R := (Finset.mem_inter.mp ((Finset.ext_iff.mp hRT q).mpr (by simp))).1
  have hzL : z ∈ L := (Finset.mem_inter.mp ((Finset.ext_iff.mp hLT z).mpr (by simp))).1
  have htL : t ∈ L := (Finset.mem_inter.mp ((Finset.ext_iff.mp hLT t).mpr (by simp))).1
  have huU : u ∈ U := by simp [U]
  have hvU : v ∈ U := by simp [U]
  have hcU : c ∈ U := by simp [U]
  have huC : u ∈ C u := (Finset.mem_inter.mp ((Finset.ext_iff.mp (hC u huU).1 u).mpr (Finset.mem_singleton_self u))).1
  have hvC : v ∈ C v := (Finset.mem_inter.mp ((Finset.ext_iff.mp (hC v hvU).1 v).mpr (Finset.mem_singleton_self v))).1
  have hcC : c ∈ C c := (Finset.mem_inter.mp ((Finset.ext_iff.mp (hC c hcU).1 c).mpr (Finset.mem_singleton_self c))).1
  have hDisjDB : Disjoint D B := by
    rw [Finset.disjoint_left]
    intro x hxD hxB
    rcases Finset.mem_union.mp hxD with hxA | hxT
    · exact Finset.disjoint_left.mp hsep.1 hxA hxB
    · exact ((hT x).mp hxT).2 hxB
  have hDisjRL : Disjoint R L := by
    rw [Finset.disjoint_left]
    intro x hxR hxL
    exact (Finset.mem_sdiff.mp (hL_sub hxL)).2 hxR
  have hL_reach := path_minus_last_reach l hlpath hzt
  have hLminus_conn : ∀ a ∈ L \ {t}, ∀ b ∈ L \ {t},
      Within G.graph (fun y => y ∈ L \ {t}) a b := by
    intro a ha b hb
    exact Within.trans (within_symm (hL_reach.1 a ha)) (hL_reach.1 b hb)
  -- Define minor H on Fin (B.card + 6)
  let eB := B.equivFin
  let eSum : Fin (B.card + 6) ≃ Fin B.card ⊕ Fin 6 := finSumFinEquiv.symm
  let bagSet : Fin (B.card + 6) → Finset (Fin G.n) := fun i =>
    match eSum i with
    | Sum.inl k => {(eB.symm k).1}
    | Sum.inr 0 => R
    | Sum.inr 1 => L \ {t}
    | Sum.inr 2 => {t}
    | Sum.inr 3 => C u
    | Sum.inr 4 => C v
    | Sum.inr 5 => C c
  have hbag_sub : ∀ i, ∀ x ∈ bagSet i, match eSum i with
      | Sum.inl _ => x ∈ B
      | Sum.inr _ => x ∈ D := by
    intro i x hx
    cases h : eSum i with
    | inl k =>
      simp only [bagSet, h, Finset.mem_singleton] at hx
      subst hx
      exact (eB.symm k).2
    | inr m =>
      fin_cases m <;> simp only [bagSet, h] at hx
      · exact hR_sub hx
      · exact (Finset.mem_sdiff.mp (hL_sub (Finset.mem_sdiff.mp hx).1)).1
      · rw [Finset.mem_singleton] at hx; subst hx; exact Finset.mem_union_right _ htT
      · exact (Finset.mem_sdiff.mp ((hC u huU).2.1 hx)).1
      · exact (Finset.mem_sdiff.mp ((hC v hvU).2.1 hx)).1
      · exact (Finset.mem_sdiff.mp ((hC c hcU).2.1 hx)).1
  have hexcl : ∀ {i j : Fin (B.card + 6)} {x : Fin G.n},
      x ∈ bagSet i → x ∈ bagSet j → i = j := by
    intro i j x hxi hxj
    apply eSum.injective
    have hi := hbag_sub i x hxi
    have hj := hbag_sub j x hxj
    cases hi_e : eSum i with
    | inl ki =>
      cases hj_e : eSum j with
      | inl kj =>
        simp only [bagSet, hi_e, Finset.mem_singleton] at hxi
        simp only [bagSet, hj_e, Finset.mem_singleton] at hxj
        have hval : (eB.symm ki).1 = (eB.symm kj).1 := hxi.symm.trans hxj
        have hk : ki = kj := eB.symm.injective (Subtype.ext hval)
        subst hk; rfl
      | inr mj =>
        simp only [hi_e] at hi; simp only [hj_e] at hj
        exact absurd hj (Finset.disjoint_left.mp hDisjDB.symm hi)
    | inr mi =>
      cases hj_e : eSum j with
      | inl kj =>
        simp only [hi_e] at hi; simp only [hj_e] at hj
        exact absurd hi (Finset.disjoint_left.mp hDisjDB.symm hj)
      | inr mj =>
        congr 1
        fin_cases mi <;> fin_cases mj <;> try rfl
        all_goals simp only [bagSet, hi_e, hj_e] at hxi hxj
        all_goals exfalso
        · exact (Finset.mem_sdiff.mp (hL_sub (Finset.mem_sdiff.mp hxj).1)).2 hxi
        · rw [Finset.mem_singleton] at hxj; subst hxj; exact (Finset.mem_sdiff.mp (hL_sub htL)).2 hxi
        · exact (Finset.mem_sdiff.mp ((hC u huU).2.1 hxj)).2 (Finset.mem_union_left _ hxi)
        · exact (Finset.mem_sdiff.mp ((hC v hvU).2.1 hxj)).2 (Finset.mem_union_left _ hxi)
        · exact (Finset.mem_sdiff.mp ((hC c hcU).2.1 hxj)).2 (Finset.mem_union_left _ hxi)
        · exact (Finset.mem_sdiff.mp (hL_sub (Finset.mem_sdiff.mp hxi).1)).2 hxj
        · rw [Finset.mem_singleton] at hxj; exact (Finset.mem_sdiff.mp hxi).2 (Finset.mem_singleton.mpr hxj)
        · exact (Finset.mem_sdiff.mp ((hC u huU).2.1 hxj)).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxi).1)
        · exact (Finset.mem_sdiff.mp ((hC v hvU).2.1 hxj)).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxi).1)
        · exact (Finset.mem_sdiff.mp ((hC c hcU).2.1 hxj)).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxi).1)
        · rw [Finset.mem_singleton] at hxi; subst hxi; exact (Finset.mem_sdiff.mp (hL_sub htL)).2 hxj
        · rw [Finset.mem_singleton] at hxi; exact (Finset.mem_sdiff.mp hxj).2 (Finset.mem_singleton.mpr hxi)
        · rw [Finset.mem_singleton] at hxi; subst hxi; exact (Finset.mem_sdiff.mp ((hC u huU).2.1 hxj)).2 (Finset.mem_union_right _ htL)
        · rw [Finset.mem_singleton] at hxi; subst hxi; exact (Finset.mem_sdiff.mp ((hC v hvU).2.1 hxj)).2 (Finset.mem_union_right _ htL)
        · rw [Finset.mem_singleton] at hxi; subst hxi; exact (Finset.mem_sdiff.mp ((hC c hcU).2.1 hxj)).2 (Finset.mem_union_right _ htL)
        · exact (Finset.mem_sdiff.mp ((hC u huU).2.1 hxi)).2 (Finset.mem_union_left _ hxj)
        · exact (Finset.mem_sdiff.mp ((hC u huU).2.1 hxi)).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxj).1)
        · rw [Finset.mem_singleton] at hxj; subst hxj; exact (Finset.mem_sdiff.mp ((hC u huU).2.1 hxi)).2 (Finset.mem_union_right _ htL)
        · exact Finset.disjoint_left.mp (hCsep u huU v hvU huv).1 hxi hxj
        · exact Finset.disjoint_left.mp (hCsep u huU c hcU huc).1 hxi hxj
        · exact (Finset.mem_sdiff.mp ((hC v hvU).2.1 hxi)).2 (Finset.mem_union_left _ hxj)
        · exact (Finset.mem_sdiff.mp ((hC v hvU).2.1 hxi)).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxj).1)
        · rw [Finset.mem_singleton] at hxj; subst hxj; exact (Finset.mem_sdiff.mp ((hC v hvU).2.1 hxi)).2 (Finset.mem_union_right _ htL)
        · exact Finset.disjoint_left.mp (hCsep v hvU u huU huv.symm).1 hxi hxj
        · exact Finset.disjoint_left.mp (hCsep v hvU c hcU hvc).1 hxi hxj
        · exact (Finset.mem_sdiff.mp ((hC c hcU).2.1 hxi)).2 (Finset.mem_union_left _ hxj)
        · exact (Finset.mem_sdiff.mp ((hC c hcU).2.1 hxi)).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxj).1)
        · rw [Finset.mem_singleton] at hxj; subst hxj; exact (Finset.mem_sdiff.mp ((hC c hcU).2.1 hxi)).2 (Finset.mem_union_right _ htL)
        · exact Finset.disjoint_left.mp (hCsep c hcU u huU huc.symm).1 hxi hxj
        · exact Finset.disjoint_left.mp (hCsep c hcU v hvU hvc.symm).1 hxi hxj
  let H : Graph :=
    { n := B.card + 6
      graph :=
        { Adj := fun i j => i ≠ j ∧ ∃ x ∈ bagSet i, ∃ y ∈ bagSet j, G.graph.Adj x y
          symm := ⟨fun _ _ ⟨hne, x, hx, y, hy, e⟩ => ⟨hne.symm, y, hy, x, hx, e.symm⟩⟩
          loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ } }
  have hinhab : ∀ i : Fin H.n, ∃ x, x ∈ bagSet i := by
    intro i
    cases hi : eSum i with
    | inl k => exact ⟨(eB.symm k).1, by simp [bagSet, hi]⟩
    | inr m =>
      fin_cases m <;> simp only [bagSet, hi]
      · exact ⟨p, hpR⟩
      · exact ⟨z, Finset.mem_sdiff.mpr ⟨hzL, by simp [hzt]⟩⟩
      · exact ⟨t, Finset.mem_singleton.mpr rfl⟩
      · exact ⟨u, huC⟩
      · exact ⟨v, hvC⟩
      · exact ⟨c, hcC⟩
  have hconn : ∀ i : Fin H.n, ∀ x y, x ∈ bagSet i → y ∈ bagSet i →
      Within G.graph (fun v => v ∈ bagSet i) x y := by
    intro i x y hx hy
    cases hi : eSum i with
    | inl k =>
      simp only [bagSet, hi, Finset.mem_singleton] at hx hy
      subst hx hy; exact Within.refl (by simp [bagSet, hi])
    | inr m =>
      fin_cases m <;> simp only [bagSet, hi] at hx hy ⊢
      · exact hRconn x hx y hy
      · exact hLminus_conn x hx y hy
      · rw [Finset.mem_singleton] at hx hy; subst hx hy; exact Within.refl (Finset.mem_singleton.mpr rfl)
      · exact (hC u huU).2.2.1 x hx y hy
      · exact (hC v hvU).2.2.1 x hx y hy
      · exact (hC c hcU).2.2.1 x hx y hy
  have hmodel : Model H.graph G.graph :=
    { bag := fun i x => x ∈ bagSet i
      inhabited := hinhab
      exclusive := fun hx hy => hexcl hx hy
      connected := fun hx hy => hconn _ _ _ hx hy
      contact := fun ⟨_, x, hx, y, hy, e⟩ => ⟨x, y, hx, hy, e⟩ }
  have hTcard : T.card = 7 := by
    rw [hTset]
    have h7 := List.toFinset_card_of_nodup hnodup
    simpa using h7
  have hDisjBT : Disjoint B T := by
    rw [Finset.disjoint_left]
    intro x hxB hxT
    exact ((hT x).mp hxT).2 hxB
  have hHlt : H.n < G.n := by
    have hle : (B ∪ T).card ≤ G.n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (B ∪ T)
    rw [Finset.card_union_of_disjoint hDisjBT, hTcard] at hle
    change B.card + 6 < G.n
    omega
  have hproper_minor : H.ProperMinor G := by
    refine ⟨⟨hmodel⟩, ?_⟩
    rintro ⟨iso⟩
    have hcard := iso.card_eq
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨col0⟩ := hcrit.2 H hproper_minor
  let vR : Fin H.n := eSum.symm (Sum.inr 0)
  let vL : Fin H.n := eSum.symm (Sum.inr 1)
  let vt : Fin H.n := eSum.symm (Sum.inr 2)
  let vu : Fin H.n := eSum.symm (Sum.inr 3)
  let vv : Fin H.n := eSum.symm (Sum.inr 4)
  let vc : Fin H.n := eSum.symm (Sum.inr 5)
  have hvRL : H.graph.Adj vR vL := by
    refine ⟨by intro h; have := congrArg eSum h; simp [vR, vL] at this, ?_⟩
    obtain ⟨a, ha, b, hb, e⟩ := htouchz
    rw [Finset.mem_singleton] at ha; rw [ha] at e
    have hbR : b ∈ R := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> assumption
    exact ⟨b, by simp [bagSet, vR, hbR], z, by simp [bagSet, vL, hzL, hzt], e.symm⟩
  have hvRt : H.graph.Adj vR vt := by
    refine ⟨by intro h; have := congrArg eSum h; simp [vR, vt] at this, ?_⟩
    obtain ⟨a, ha, b, hb, e⟩ := htoucht
    rw [Finset.mem_singleton] at ha; rw [ha] at e
    have hbR : b ∈ R := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> assumption
    exact ⟨b, by simp [bagSet, vR, hbR], t, by simp [bagSet, vt], e.symm⟩
  have hvLt : H.graph.Adj vL vt := by
    refine ⟨by intro h; have := congrArg eSum h; simp [vL, vt] at this, ?_⟩
    obtain ⟨y, hy, e⟩ := hL_reach.2
    exact ⟨y, by dsimp only [bagSet, vL]; rw [eSum.apply_symm_apply]; exact hy, t, by simp [bagSet, vt], e⟩
  have hvut : H.graph.Adj vu vt := by
    refine ⟨by intro h; have := congrArg eSum h; simp [vu, vt] at this,
      u, by simp [bagSet, vu, huC], t, by simp [bagSet, vt], hut⟩
  have hvvL : H.graph.Adj vv vL := by
    refine ⟨by intro h; have := congrArg eSum h; simp [vv, vL] at this,
      v, by simp [bagSet, vv, hvC], z, by simp [bagSet, vL, hzL, hzt], hvz⟩
  have hvcL : H.graph.Adj vc vL := by
    refine ⟨by intro h; have := congrArg eSum h; simp [vc, vL] at this,
      c, by simp [bagSet, vc, hcC], z, by simp [bagSet, vL, hzL, hzt], hcz⟩
  have hvct : H.graph.Adj vc vt := by
    refine ⟨by intro h; have := congrArg eSum h; simp [vc, vt] at this,
      c, by simp [bagSet, vc, hcC], t, by simp [bagSet, vt], hct⟩
  obtain ⟨τ, hτR, hτL, hτt⟩ := exists_perm_three (col0 vR) (col0 vL) (col0 vt)
    (col0.valid hvRL) (col0.valid hvRt) (col0.valid hvLt)
  let col : Fin H.n → Fin 6 := fun i => τ (col0 i)
  have hcol_valid : ∀ i j : Fin H.n, H.graph.Adj i j → col i ≠ col j :=
    fun i j hij h => col0.valid hij (τ.injective h)
  have hcolR : col vR = 1 := hτR
  have hcolL : col vL = 2 := hτL
  have hcolt : col vt = 3 := hτt
  have hcolu_ne3 : col vu ≠ 3 := hcolt ▸ hcol_valid vu vt hvut
  have hcolv_ne2 : col vv ≠ 2 := hcolL ▸ hcol_valid vv vL hvvL
  have hcolc_ne2 : col vc ≠ 2 := hcolL ▸ hcol_valid vc vL hvcL
  have hcolc_ne3 : col vc ≠ 3 := hcolt ▸ hcol_valid vc vt hvct
  -- Helper: if col (va) = 1, then C a has no edge to R
  have no_edge_R_if_1 : ∀ a ∈ U, (if a = u then col vu else if a = v then col vv else col vc) = 1 →
      ∀ x ∈ C a, ∀ y ∈ R, ¬ G.graph.Adj x y := by
    intro a ha hcol1 x hx y hy e
    have hvR_bag : bagSet vR = R := by dsimp only [bagSet, vR]; rw [eSum.apply_symm_apply]
    split_ifs at hcol1 with hau hav
    · subst hau
      have hadj : H.graph.Adj vu vR := ⟨by intro h; have := congrArg eSum h; simp only [vu, vR, eSum.apply_symm_apply] at this; exact absurd (Sum.inr.inj this) (by decide),
        x, by dsimp only [bagSet, vu]; rw [eSum.apply_symm_apply]; exact hx, y, hvR_bag.symm ▸ hy, e⟩
      exact hcol_valid vu vR hadj (hcol1.trans hcolR.symm)
    · subst hav
      have hadj : H.graph.Adj vv vR := ⟨by intro h; have := congrArg eSum h; simp only [vv, vR, eSum.apply_symm_apply] at this; exact absurd (Sum.inr.inj this) (by decide),
        x, by dsimp only [bagSet, vv]; rw [eSum.apply_symm_apply]; exact hx, y, hvR_bag.symm ▸ hy, e⟩
      exact hcol_valid vv vR hadj (hcol1.trans hcolR.symm)
    · have hac : a = c := by
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact absurd rfl hau
        · exact absurd rfl hav
        · rfl
      subst hac
      have hadj : H.graph.Adj vc vR := ⟨by intro h; have := congrArg eSum h; simp only [vc, vR, eSum.apply_symm_apply] at this; exact absurd (Sum.inr.inj this) (by decide),
        x, by dsimp only [bagSet, vc]; rw [eSum.apply_symm_apply]; exact hx, y, hvR_bag.symm ▸ hy, e⟩
      exact hcol_valid vc vR hadj (hcol1.trans hcolR.symm)
  -- Helper: if col (va) = 2, then C a has no edge to L \ {t}
  have no_edge_Lminus_if_2 : ∀ a ∈ U, (if a = u then col vu else if a = v then col vv else col vc) = 2 →
      ∀ x ∈ C a, ∀ y ∈ L \ {t}, ¬ G.graph.Adj x y := by
    intro a ha hcol2 x hx y hy e
    have hvL_bag : bagSet vL = L \ {t} := by dsimp only [bagSet, vL]; rw [eSum.apply_symm_apply]
    split_ifs at hcol2 with hau hav
    · subst hau
      have hadj : H.graph.Adj vu vL := ⟨by intro h; have := congrArg eSum h; simp only [vu, vL, eSum.apply_symm_apply] at this; exact absurd (Sum.inr.inj this) (by decide),
        x, by dsimp only [bagSet, vu]; rw [eSum.apply_symm_apply]; exact hx, y, hvL_bag.symm ▸ hy, e⟩
      exact hcol_valid vu vL hadj (hcol2.trans hcolL.symm)
    · subst hav
      have hadj : H.graph.Adj vv vL := ⟨by intro h; have := congrArg eSum h; simp only [vv, vL, eSum.apply_symm_apply] at this; exact absurd (Sum.inr.inj this) (by decide),
        x, by dsimp only [bagSet, vv]; rw [eSum.apply_symm_apply]; exact hx, y, hvL_bag.symm ▸ hy, e⟩
      exact hcol_valid vv vL hadj (hcol2.trans hcolL.symm)
    · have hac : a = c := by
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact absurd rfl hau
        · exact absurd rfl hav
        · rfl
      subst hac
      have hadj : H.graph.Adj vc vL := ⟨by intro h; have := congrArg eSum h; simp only [vc, vL, eSum.apply_symm_apply] at this; exact absurd (Sum.inr.inj this) (by decide),
        x, by dsimp only [bagSet, vc]; rw [eSum.apply_symm_apply]; exact hx, y, hvL_bag.symm ▸ hy, e⟩
      exact hcol_valid vc vL hadj (hcol2.trans hcolL.symm)
  -- Helper: from any σ fixing 1,2,3 and any proper g on D with fixed g and g a = σ (col va) for a ∈ U, derive False
  have glue_contra : ∀ (σ : Equiv.Perm (Fin 6)),
      σ 1 = 1 → σ 2 = 2 → σ 3 = 3 →
      ∀ g : Fin G.n → Fin 6, proper g → fixed g →
      g u = σ (col vu) → g v = σ (col vv) → g c = σ (col vc) → False := by
    intro σ hσ1 hσ2 hσ3 g hg hgfix hgu hgv hgc
    let h_opp : Fin G.n → Fin 6 := fun x =>
      if hx : x ∈ B then σ (col (eSum.symm (Sum.inl (eB ⟨x, hx⟩))))
      else if x = p ∨ x = q then 1
      else if x = z then 2
      else if x = t then 3
      else if x = u then σ (col vu)
      else if x = v then σ (col vv)
      else σ (col vc)
    have h_opp_B : ∀ x (hx : x ∈ B),
        h_opp x = σ (col (eSum.symm (Sum.inl (eB ⟨x, hx⟩)))) := by
      intro x hx; simp [h_opp, hx]
    have h_opp_T : ∀ x ∈ T, h_opp x = g x := by
      intro x hxT
      have hxB : x ∉ B := ((hT x).mp hxT).2
      rw [hTset] at hxT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
      rcases hxT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [h_opp, hxB, hgfix.1]
      · simp [h_opp, hxB, hgfix.2.1]
      · simp [h_opp, hxB, hpz.symm, hqz.symm, hgfix.2.2.1]
      · simp [h_opp, hxB, hpt.symm, hqt.symm, hzt.symm, hgfix.2.2.2]
      · simp [h_opp, hxB, hpu.symm, hqu.symm, hzu.symm, htu.symm, hgu]
      · simp [h_opp, hxB, hpv.symm, hqv.symm, hzv.symm, htv.symm, huv.symm, hgv]
      · simp [h_opp, hxB, hpc.symm, hqc.symm, hzc.symm, htc.symm, huc.symm, hvc.symm, hgc]
    -- Map each x ∉ A to its vertex in H
    let rep : Fin G.n → Fin H.n := fun x =>
      if hx : x ∈ B then eSum.symm (Sum.inl (eB ⟨x, hx⟩))
      else if x = p ∨ x = q then vR
      else if x = z then vL
      else if x = t then vt
      else if x = u then vu
      else if x = v then vv
      else vc
    have hrep_mem : ∀ x, x ∉ A → x ∈ bagSet (rep x) := by
      intro x hxA
      by_cases hxB : x ∈ B
      · simp [rep, hxB, bagSet]
      · have hxT : x ∈ T := (hT x).mpr ⟨hxA, hxB⟩
        rw [hTset] at hxT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
        rcases hxT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [rep, hxB, bagSet, vR, hpR]
        · simp [rep, hxB, bagSet, vR, hqR]
        · simp [rep, hxB, bagSet, vL, hpz.symm, hqz.symm, hzL, hzt]
        · simp [rep, hxB, bagSet, vt, hpt.symm, hqt.symm, hzt.symm]
        · simp [rep, hxB, bagSet, vu, hpu.symm, hqu.symm, hzu.symm, htu.symm, huC]
        · simp [rep, hxB, bagSet, vv, hpv.symm, hqv.symm, hzv.symm, htv.symm, huv.symm, hvC]
        · simp [rep, hxB, bagSet, vc, hpc.symm, hqc.symm, hzc.symm, htc.symm, huc.symm, hvc.symm, hcC]
    have h_opp_eq : ∀ x, x ∉ A → h_opp x = σ (col (rep x)) := by
      intro x hxA
      by_cases hxB : x ∈ B
      · simp [h_opp, rep, hxB]
      · have hxT : x ∈ T := (hT x).mpr ⟨hxA, hxB⟩
        rw [hTset] at hxT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
        rcases hxT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [h_opp, rep, hxB, hcolR, hσ1]
        · simp [h_opp, rep, hxB, hcolR, hσ1]
        · simp [h_opp, rep, hxB, hpz.symm, hqz.symm, hcolL, hσ2]
        · simp [h_opp, rep, hxB, hpt.symm, hqt.symm, hzt.symm, hcolt, hσ3]
        · simp [h_opp, rep, hxB, hpu.symm, hqu.symm, hzu.symm, htu.symm]
        · simp [h_opp, rep, hxB, hpv.symm, hqv.symm, hzv.symm, htv.symm, huv.symm]
        · simp [h_opp, rep, hxB, hpc.symm, hqc.symm, hzc.symm, htc.symm, huc.symm, hvc.symm]
    have h_opp_proper : ∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → h_opp x ≠ h_opp y := by
      intro x hxA y hyA e
      rw [h_opp_eq x hxA, h_opp_eq y hyA]
      intro heq
      have hcol_eq : col (rep x) = col (rep y) := σ.injective heq
      by_cases hrep_eq : rep x = rep y
      · -- Only possible if both are in the same bag, i.e. {p, q}
        have hxm := hrep_mem x hxA
        have hym := hrep_mem y hyA
        rw [hrep_eq] at hxm
        by_cases hxB : x ∈ B
        · have hyB : y ∈ B := by
            by_contra hyB'
            have h_eq := congrArg eSum hrep_eq
            have h1 : ∃ k, eSum (rep x) = Sum.inl k := by
              dsimp only [rep]; rw [dite_eq_left hxB, eSum.apply_symm_apply]; exact ⟨_, rfl⟩
            have h2 : ∃ i : Fin 6, eSum (rep y) = Sum.inr i := by
              dsimp only [rep]; rw [dite_eq_right hyB']
              by_cases h_pq : y = p ∨ y = q
              · rw [ite_eq_left h_pq]; exact ⟨0, by simp only [vR, eSum.apply_symm_apply]⟩
              · rw [ite_eq_right h_pq]; by_cases h_z : y = z
                · rw [ite_eq_left h_z]; exact ⟨1, by simp only [vL, eSum.apply_symm_apply]⟩
                · rw [ite_eq_right h_z]; by_cases h_t : y = t
                  · rw [ite_eq_left h_t]; exact ⟨2, by simp only [vt, eSum.apply_symm_apply]⟩
                  · rw [ite_eq_right h_t]; by_cases h_u : y = u
                    · rw [ite_eq_left h_u]; exact ⟨3, by simp only [vu, eSum.apply_symm_apply]⟩
                    · rw [ite_eq_right h_u]; by_cases h_v : y = v
                      · rw [ite_eq_left h_v]; exact ⟨4, by simp only [vv, eSum.apply_symm_apply]⟩
                      · rw [ite_eq_right h_v]; exact ⟨5, by simp only [vc, eSum.apply_symm_apply]⟩
            obtain ⟨k, hk⟩ := h1; obtain ⟨i, hi⟩ := h2
            rw [hk, hi] at h_eq; cases h_eq
          -- Wait: if x ∈ B, rep x = inl ..., so if rep x = rep y, then y ∈ B and eB x = eB y, so x = y
          have : ∃ ky, eSum (rep y) = Sum.inl ky := by
            rw [← hrep_eq]; simp [rep, hxB]
          obtain ⟨ky, hky⟩ := this
          simp only [bagSet, hky, Finset.mem_singleton] at hxm hym
          exact e.ne (hxm.trans hym.symm)
        · have hxT : x ∈ T := (hT x).mpr ⟨hxA, hxB⟩
          have hyB : y ∉ B := by
            intro hyB
            have h_eq := congrArg eSum hrep_eq
            have h1 : ∃ i : Fin 6, eSum (rep x) = Sum.inr i := by
              dsimp only [rep]; rw [dite_eq_right hxB]
              by_cases h_pq : x = p ∨ x = q
              · rw [ite_eq_left h_pq]; exact ⟨0, by simp only [vR, eSum.apply_symm_apply]⟩
              · rw [ite_eq_right h_pq]; by_cases h_z : x = z
                · rw [ite_eq_left h_z]; exact ⟨1, by simp only [vL, eSum.apply_symm_apply]⟩
                · rw [ite_eq_right h_z]; by_cases h_t : x = t
                  · rw [ite_eq_left h_t]; exact ⟨2, by simp only [vt, eSum.apply_symm_apply]⟩
                  · rw [ite_eq_right h_t]; by_cases h_u : x = u
                    · rw [ite_eq_left h_u]; exact ⟨3, by simp only [vu, eSum.apply_symm_apply]⟩
                    · rw [ite_eq_right h_u]; by_cases h_v : x = v
                      · rw [ite_eq_left h_v]; exact ⟨4, by simp only [vv, eSum.apply_symm_apply]⟩
                      · rw [ite_eq_right h_v]; exact ⟨5, by simp only [vc, eSum.apply_symm_apply]⟩
            have h2 : ∃ k, eSum (rep y) = Sum.inl k := by
              dsimp only [rep]; rw [dite_eq_left hyB, eSum.apply_symm_apply]; exact ⟨_, rfl⟩
            obtain ⟨i, hi⟩ := h1; obtain ⟨k, hk⟩ := h2
            rw [hi, hk] at h_eq; cases h_eq
          have hyT : y ∈ T := (hT y).mpr ⟨hyA, hyB⟩
          let idx : Fin G.n → Fin 6 := fun a =>
            if a = p ∨ a = q then 0 else if a = z then 1 else if a = t then 2
            else if a = u then 3 else if a = v then 4 else 5
          have rep_idx : ∀ a, a ∉ B → rep a = eSum.symm (Sum.inr (idx a)) := by
            intro a haB
            dsimp only [rep, idx]; rw [dite_eq_right haB]
            by_cases h_pq : a = p ∨ a = q
            · rw [ite_eq_left h_pq, ite_eq_left h_pq]
            · rw [ite_eq_right h_pq, ite_eq_right h_pq]; by_cases h_z : a = z
              · rw [ite_eq_left h_z, ite_eq_left h_z]
              · rw [ite_eq_right h_z, ite_eq_right h_z]; by_cases h_t : a = t
                · rw [ite_eq_left h_t, ite_eq_left h_t]
                · rw [ite_eq_right h_t, ite_eq_right h_t]; by_cases h_u : a = u
                  · rw [ite_eq_left h_u, ite_eq_left h_u]
                  · rw [ite_eq_right h_u, ite_eq_right h_u]; by_cases h_v : a = v
                    · rw [ite_eq_left h_v, ite_eq_left h_v]
                    · rw [ite_eq_right h_v, ite_eq_right h_v]
          have idx_val : ∀ a ∈ T, (a = p ∨ a = q) ∧ idx a = 0 ∨ a = z ∧ idx a = 1 ∨ a = t ∧ idx a = 2 ∨
              a = u ∧ idx a = 3 ∨ a = v ∧ idx a = 4 ∨ a = c ∧ idx a = 5 := by
            intro a haT
            rw [hTset] at haT; simp only [Finset.mem_insert, Finset.mem_singleton] at haT
            rcases haT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl ⟨Or.inl rfl, ite_eq_left (Or.inl rfl)⟩
            · exact Or.inl ⟨Or.inr rfl, ite_eq_left (Or.inr rfl)⟩
            · exact Or.inr (Or.inl ⟨rfl, by dsimp only [idx]; rw [ite_eq_right (by rintro (h | h); exact hpz.symm h; exact hqz.symm h), ite_eq_left rfl]⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only [idx]; rw [ite_eq_right (by rintro (h | h); exact hpt.symm h; exact hqt.symm h), ite_eq_right hzt.symm, ite_eq_left rfl]⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only [idx]; rw [ite_eq_right (by rintro (h | h); exact hpu.symm h; exact hqu.symm h), ite_eq_right hzu.symm, ite_eq_right htu.symm, ite_eq_left rfl]⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only [idx]; rw [ite_eq_right (by rintro (h | h); exact hpv.symm h; exact hqv.symm h), ite_eq_right hzv.symm, ite_eq_right htv.symm, ite_eq_right huv.symm, ite_eq_left rfl]⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp only [idx]; rw [ite_eq_right (by rintro (h | h); exact hpc.symm h; exact hqc.symm h), ite_eq_right hzc.symm, ite_eq_right htc.symm, ite_eq_right huc.symm, ite_eq_right hvc.symm]⟩))))
          have hx_not_pq : ∀ x' y', x' ∈ T → y' ∈ T → x' ∉ B → ¬ (x' = p ∨ x' = q) → rep x' = rep y' → x' = y' := by
            intro x' y' hx' hx'y' hx'B hnx hxy
            have hy'B : y' ∉ B := ((hT y').mp hx'y').2
            rw [rep_idx x' hx'B, rep_idx y' hy'B] at hxy
            have hidx : idx x' = idx y' := Sum.inr.inj (eSum.symm.injective hxy)
            rcases idx_val x' hx' with ⟨hxpq, _⟩ | ⟨rfl, hx1⟩ | ⟨rfl, hx2⟩ | ⟨rfl, hx3⟩ | ⟨rfl, hx4⟩ | ⟨rfl, hx5⟩
            · exact absurd hxpq hnx
            · rcases idx_val y' hx'y' with ⟨_, hy0⟩ | ⟨rfl, _⟩ | ⟨_, hy2⟩ | ⟨_, hy3⟩ | ⟨_, hy4⟩ | ⟨_, hy5⟩
              · exact absurd (hx1.symm.trans (hidx.trans hy0)) (by decide)
              · rfl
              · exact absurd (hx1.symm.trans (hidx.trans hy2)) (by decide)
              · exact absurd (hx1.symm.trans (hidx.trans hy3)) (by decide)
              · exact absurd (hx1.symm.trans (hidx.trans hy4)) (by decide)
              · exact absurd (hx1.symm.trans (hidx.trans hy5)) (by decide)
            · rcases idx_val y' hx'y' with ⟨_, hy0⟩ | ⟨_, hy1⟩ | ⟨rfl, _⟩ | ⟨_, hy3⟩ | ⟨_, hy4⟩ | ⟨_, hy5⟩
              · exact absurd (hx2.symm.trans (hidx.trans hy0)) (by decide)
              · exact absurd (hx2.symm.trans (hidx.trans hy1)) (by decide)
              · rfl
              · exact absurd (hx2.symm.trans (hidx.trans hy3)) (by decide)
              · exact absurd (hx2.symm.trans (hidx.trans hy4)) (by decide)
              · exact absurd (hx2.symm.trans (hidx.trans hy5)) (by decide)
            · rcases idx_val y' hx'y' with ⟨_, hy0⟩ | ⟨_, hy1⟩ | ⟨_, hy2⟩ | ⟨rfl, _⟩ | ⟨_, hy4⟩ | ⟨_, hy5⟩
              · exact absurd (hx3.symm.trans (hidx.trans hy0)) (by decide)
              · exact absurd (hx3.symm.trans (hidx.trans hy1)) (by decide)
              · exact absurd (hx3.symm.trans (hidx.trans hy2)) (by decide)
              · rfl
              · exact absurd (hx3.symm.trans (hidx.trans hy4)) (by decide)
              · exact absurd (hx3.symm.trans (hidx.trans hy5)) (by decide)
            · rcases idx_val y' hx'y' with ⟨_, hy0⟩ | ⟨_, hy1⟩ | ⟨_, hy2⟩ | ⟨_, hy3⟩ | ⟨rfl, _⟩ | ⟨_, hy5⟩
              · exact absurd (hx4.symm.trans (hidx.trans hy0)) (by decide)
              · exact absurd (hx4.symm.trans (hidx.trans hy1)) (by decide)
              · exact absurd (hx4.symm.trans (hidx.trans hy2)) (by decide)
              · exact absurd (hx4.symm.trans (hidx.trans hy3)) (by decide)
              · rfl
              · exact absurd (hx4.symm.trans (hidx.trans hy5)) (by decide)
            · rcases idx_val y' hx'y' with ⟨_, hy0⟩ | ⟨_, hy1⟩ | ⟨_, hy2⟩ | ⟨_, hy3⟩ | ⟨_, hy4⟩ | ⟨rfl, _⟩
              · exact absurd (hx5.symm.trans (hidx.trans hy0)) (by decide)
              · exact absurd (hx5.symm.trans (hidx.trans hy1)) (by decide)
              · exact absurd (hx5.symm.trans (hidx.trans hy2)) (by decide)
              · exact absurd (hx5.symm.trans (hidx.trans hy3)) (by decide)
              · exact absurd (hx5.symm.trans (hidx.trans hy4)) (by decide)
              · rfl
          by_cases hxpq : x = p ∨ x = q
          · by_cases hypq : y = p ∨ y = q
            · have hfx1 : f x = 1 := by rcases hxpq with rfl | rfl <;> [exact hffix.1; exact hffix.2.1]
              have hfy1 : f y = 1 := by rcases hypq with rfl | rfl <;> [exact hffix.1; exact hffix.2.1]
              exact hf x (Finset.mem_union_right _ hxT) y (Finset.mem_union_right _ hyT) e (hfx1.trans hfy1.symm)
            · exact e.ne (hx_not_pq y x hyT hxT hyB hypq hrep_eq.symm).symm
          · exact e.ne (hx_not_pq x y hxT hyT hxB hxpq hrep_eq)
      · obtain ⟨rx, hrx⟩ : ∃ rx, rx = rep x := ⟨rep x, rfl⟩
        obtain ⟨ry, hry⟩ : ∃ ry, ry = rep y := ⟨rep y, rfl⟩
        rw [← hrx, ← hry] at hrep_eq hcol_eq
        have hxm : x ∈ bagSet rx := hrx ▸ hrep_mem x hxA
        have hym : y ∈ bagSet ry := hry ▸ hrep_mem y hyA
        exact hcol_valid rx ry ⟨hrep_eq, x, hxm, y, hym, e⟩ hcol_eq
    exact hcrit.1 (PaperFour.Glue.partition_glue G 6 A B g h_opp hsep
      (fun x hxB y hyB e => hg x
        (if hxA : x ∈ A then Finset.mem_union_left T hxA else Finset.mem_union_right A ((hT x).mpr ⟨hxA, hxB⟩)) y
        (if hyA : y ∈ A then Finset.mem_union_left T hyA else Finset.mem_union_right A ((hT y).mpr ⟨hyA, hyB⟩)) e)
      h_opp_proper
      (fun x hxA hxB y hyA hyB => by
        rw [h_opp_T x ((hT x).mpr ⟨hxA, hxB⟩), h_opp_T y ((hT y).mpr ⟨hyA, hyB⟩)]))
  -- Now split on whether col vv = 3
  by_cases hv3 : col vv = 3
  · -- Case 3: col vv = 3
    -- First, get σ fixing 1,2,3 such that σ (col vc) ∈ {1, 5} and σ (col vu) ∈ {0, 1, 2, 5}
    have hperm : ∃ σ : Equiv.Perm (Fin 6), σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3 ∧
        (σ (col vc) = 1 ∨ σ (col vc) = 5) ∧
        (σ (col vu) = 0 ∨ σ (col vu) = 1 ∨ σ (col vu) = 2 ∨ σ (col vu) = 5) := by
      by_cases hc1 : col vc = 1
      · by_cases hu_fresh : fresh (col vu)
        · obtain ⟨σ, h1, h2, h3, hux, _⟩ := exists_perm_fresh_two (col vu) (col vu) hu_fresh hu_fresh
          refine ⟨σ, h1, h2, h3, Or.inl (by rw [hc1, h1]), ?_⟩
          rcases hux with h | h <;> simp [h]
        · refine ⟨Equiv.refl _, rfl, rfl, rfl, Or.inl hc1, ?_⟩
          have : col vu = 1 ∨ col vu = 2 := fin6_eq_one_or_two (col vu) hu_fresh hcolu_ne3
          rcases this with h | h <;> simp [h]
      · have hc_fresh : fresh (col vc) := ⟨hc1, hcolc_ne2, hcolc_ne3⟩
        obtain ⟨σ, h1, h2, h3, hcs, hus⟩ := exists_perm_fresh_c5 (col vc) hc_fresh (col vu) hcolu_ne3
        exact ⟨σ, h1, h2, h3, Or.inr hcs, hus⟩
    obtain ⟨σ, hσ1, hσ2, hσ3, hσc, hσu⟩ := hperm
    let b' : Fin G.n → Fin 6 := fun a =>
      if a = u then σ (col vu) else if a = v then 3 else σ (col vc)
    have hboundary_uc : ∀ a ∈ ({u, c} : Finset (Fin G.n)), ∀ x ∈ C a, ∀ y ∈ D, y ∉ C a →
        G.graph.Adj x y → f y ≠ 0 ∧ f y ≠ b' a := by
      intro a ha x hx y hy hyCa e
      have haU : a ∈ U := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> simp [U]
      have hyRL := (hC a haU).2.2.2 x hx y hy hyCa e
      refine ⟨?_, ?_⟩
      · rcases Finset.mem_union.mp hyRL with hyR | hyL
        · rcases hfR y hyR with h | h <;> simp [h]
        · rcases hfL y hyL with h | h <;> simp [h]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with hau | hac
        · rw [hau] at hx ⊢
          simp only [b', ite_eq_left rfl]
          rcases hσu with h | h | h | h
          · rw [h]; rcases Finset.mem_union.mp hyRL with hyR | hyL
            · rcases hfR y hyR with h' | h' <;> simp [h']
            · rcases hfL y hyL with h' | h' <;> simp [h']
          · rw [h]
            have hcolu1 : col vu = 1 := σ.injective (h.trans hσ1.symm)
            rcases Finset.mem_union.mp hyRL with hyR | hyL
            · exact absurd e (no_edge_R_if_1 u huU (by rw [ite_eq_left rfl, hcolu1]) x hx y hyR)
            · rcases hfL y hyL with h' | h' <;> simp [h']
          · rw [h]
            have hcolu2 : col vu = 2 := σ.injective (h.trans hσ2.symm)
            rcases Finset.mem_union.mp hyRL with hyR | hyL
            · rcases hfR y hyR with h' | h' <;> simp [h']
            · by_cases hyt : y = t
              · subst hyt; simp [hffix.2.2.2]
              · exact absurd e (no_edge_Lminus_if_2 u huU (by rw [ite_eq_left rfl, hcolu2]) x hx y (Finset.mem_sdiff.mpr ⟨hyL, by simp [hyt]⟩))
          · rw [h]; rcases Finset.mem_union.mp hyRL with hyR | hyL
            · rcases hfR y hyR with h' | h' <;> simp [h']
            · rcases hfL y hyL with h' | h' <;> simp [h']
        · rw [hac] at hx ⊢
          simp only [b', ite_eq_right huc.symm, ite_eq_right hvc.symm]
          rcases hσc with h | h
          · rw [h]
            have hcolc1 : col vc = 1 := σ.injective (h.trans hσ1.symm)
            rcases Finset.mem_union.mp hyRL with hyR | hyL
            · exact absurd e (no_edge_R_if_1 c hcU (by simp only [ite_eq_right huc.symm, ite_eq_right hvc.symm, hcolc1]) x hx y hyR)
            · rcases hfL y hyL with h' | h' <;> simp [h']
          · rw [h]; rcases Finset.mem_union.mp hyRL with hyR | hyL
            · rcases hfR y hyR with h' | h' <;> simp [h']
            · rcases hfL y hyL with h' | h' <;> simp [h']
    obtain ⟨f1, hf1_prop, hf1_in, hf1_out⟩ := repaint_gate_blocks G D {u, c} C f b' hf
      (fun a ha => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with hau | hac
        · rw [hau]; exact Finset.Subset.trans (hC u huU).2.1 Finset.sdiff_subset
        · rw [hac]; exact Finset.Subset.trans (hC c hcU).2.1 Finset.sdiff_subset)
      (fun a ha a' ha' haa' => by
        have haU : a ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with hau | hac; rw [hau]; exact huU; rw [hac]; exact hcU
        have ha'U : a' ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at ha'; rcases ha' with ha'u | ha'c; rw [ha'u]; exact huU; rw [ha'c]; exact hcU
        exact hCsep a haU a' ha'U haa')
      hboundary_uc
    have hf1_u : f1 u = σ (col vu) := by
      rw [hf1_in u (by simp) u huC, hfU u huU, Equiv.swap_apply_left]
      simp [b']
    have hf1_c : f1 c = σ (col vc) := by
      rw [hf1_in c (by simp) c hcC, hfU c hcU, Equiv.swap_apply_left]
      simp [b', huc.symm, hvc.symm]
    have hnotin_uc_of_RL : ∀ y ∈ R ∪ L, ∀ a ∈ ({u, c} : Finset (Fin G.n)), y ∉ C a := by
      intro y hy a ha hyC
      have haU : a ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with hau | hac; rw [hau]; exact huU; rw [hac]; exact hcU
      exact (Finset.mem_sdiff.mp ((hC a haU).2.1 hyC)).2 hy
    have hf1_fix : fixed f1 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf1_out p (hnotin_uc_of_RL p (Finset.mem_union_left _ hpR)), hffix.1]
      · rw [hf1_out q (hnotin_uc_of_RL q (Finset.mem_union_left _ hqR)), hffix.2.1]
      · rw [hf1_out z (hnotin_uc_of_RL z (Finset.mem_union_right _ hzL)), hffix.2.2.1]
      · rw [hf1_out t (hnotin_uc_of_RL t (Finset.mem_union_right _ htL)), hffix.2.2.2]
    have hf1_v : f1 v = 0 := by
      have hv_notin : ∀ a ∈ ({u, c} : Finset (Fin G.n)), v ∉ C a := by
        intro a ha hvC'
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with hau | hac
        · rw [hau] at hvC'; exact Finset.disjoint_left.mp (hCsep v hvU u huU huv.symm).1 hvC hvC'
        · rw [hac] at hvC'; exact Finset.disjoint_left.mp (hCsep v hvU c hcU hvc).1 hvC hvC'
      rw [hf1_out v hv_notin, hfU v hvU]
    have hf1_R : ∀ y ∈ R, f1 y = 1 ∨ f1 y = 4 := by
      intro y hy
      rw [hf1_out y (hnotin_uc_of_RL y (Finset.mem_union_left _ hy))]
      exact hfR y hy
    have hf1_w : f1 w = 2 := by
      rw [hf1_out w (hnotin_uc_of_RL w (Finset.mem_union_right _ hwL)), hfw]
    have hf1_K : ∀ y ∈ K, f1 y ≠ 0 ∧ f1 y ≠ 3 := by
      intro y hyK
      have hKne : K.Nonempty := ⟨y, hyK⟩
      obtain ⟨k, hkK, r, hrR, ekr⟩ := hKR hKne
      have hc1_ne : σ (col vc) ≠ 1 := by
        intro h1
        have hcolc1 : col vc = 1 := σ.injective (h1.trans hσ1.symm)
        exact no_edge_R_if_1 c hcU (by simp [huc.symm, hvc.symm, hcolc1]) k (hK_sub hkK) r hrR ekr
      have hσc5 : σ (col vc) = 5 := hσc.resolve_left hc1_ne
      rw [hf1_in c (by simp) y (hK_sub hyK)]
      simp only [b', ite_eq_right huc.symm, ite_eq_right hvc.symm, hσc5]
      rcases hfK y hyK with h0 | h1
      · rw [h0, Equiv.swap_apply_left]; decide
      · rw [h1, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; decide
    -- Reachability block S of (0, 3) from v in D under f1
    let P : Fin G.n → Prop := fun x => x ∈ D ∧ (f1 x = 0 ∨ f1 x = 3)
    have hPv : P v := ⟨Finset.mem_union_right _ hvT, Or.inl hf1_v⟩
    obtain ⟨S, hvS, hS_iff, hS_P, _, hS_closed⟩ := PaperFour.ReachBlock.reach_block G P v hPv
    have hP_avoid : ∀ x, P x → x ∈ D ∧ x ∉ R ∧ x ∉ insert c K ∧ x ≠ w := by
      intro x ⟨hxD, hfx⟩
      refine ⟨hxD, ?_, ?_, ?_⟩
      · intro hxR
        rcases hf1_R x hxR with h | h <;> rcases hfx with h' | h' <;> omega
      · intro hxK
        simp only [Finset.mem_insert] at hxK
        rcases hxK with rfl | hxK
        · rcases hσc with h | h <;> rcases hfx with h' | h' <;> rw [hf1_c] at h' <;> omega
        · have hK' := hf1_K x hxK
          rcases hfx with h' | h' <;> [exact hK'.1 h'; exact hK'.2 h']
      · rintro rfl
        rcases hfx with h' | h' <;> rw [hf1_w] at h' <;> omega
    have ht_notin_S : t ∉ S := by
      intro htS
      have hw := (hS_iff t).mp htS
      exact hno_path (Within.mono hP_avoid hw)
    have hu_notin_S : u ∉ S := by
      intro huS
      have hPt : P t := ⟨Finset.mem_union_right _ htT, Or.inr hf1_fix.2.2.2⟩
      exact ht_notin_S (hS_closed u huS t hut hPt)
    have hc_notin_S : c ∉ S := by
      intro hcS
      exact (hP_avoid c (hS_P c hcS)).2.2.1 (Finset.mem_insert_self c K)
    have hp_notin_S : p ∉ S := fun h => (hP_avoid p (hS_P p h)).2.1 hpR
    have hq_notin_S : q ∉ S := fun h => (hP_avoid q (hS_P q h)).2.1 hqR
    have hz_notin_S : z ∉ S := by
      intro hzS
      rcases (hS_P z hzS).2 with h | h <;> rw [hf1_fix.2.2.1] at h <;> omega
    let g : Fin G.n → Fin 6 := fun x => if x ∈ S then Equiv.swap 0 3 (f1 x) else f1 x
    have hg_prop : proper g := by
      intro x hxD y hyD e
      by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
      · simp only [g, hxS, hyS, ite_eq_left]
        exact fun h => hf1_prop x hxD y hyD e ((Equiv.swap 0 3).injective h)
      · simp only [g, hxS, hyS, ite_eq_left, ite_eq_right, not_false_eq_true]
        have hPy : ¬ P y := fun h => hyS (hS_closed x hxS y e h)
        have hfy : f1 y ≠ 0 ∧ f1 y ≠ 3 := by
          simp only [P, not_and, not_or] at hPy
          exact hPy hyD
        rcases (hS_P x hxS).2 with h0 | h3
        · rw [h0, Equiv.swap_apply_left]; exact hfy.2.symm
        · rw [h3, Equiv.swap_apply_right]; exact hfy.1.symm
      · simp only [g, hxS, hyS, ite_eq_left, ite_eq_right, not_false_eq_true]
        have hPx : ¬ P x := fun h => hxS (hS_closed y hyS x e.symm h)
        have hfx : f1 x ≠ 0 ∧ f1 x ≠ 3 := by
          simp only [P, not_and, not_or] at hPx
          exact hPx hxD
        rcases (hS_P y hyS).2 with h0 | h3
        · rw [h0, Equiv.swap_apply_left]; exact hfx.2
        · rw [h3, Equiv.swap_apply_right]; exact hfx.1
      · simp only [g, hxS, hyS, ite_eq_right, not_false_eq_true]
        exact hf1_prop x hxD y hyD e
    have hg_fix : fixed g := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [g, hp_notin_S, hf1_fix.1]
      · simp [g, hq_notin_S, hf1_fix.2.1]
      · simp [g, hz_notin_S, hf1_fix.2.2.1]
      · simp [g, ht_notin_S, hf1_fix.2.2.2]
    have hg_u : g u = σ (col vu) := by simp [g, hu_notin_S, hf1_u]
    have hg_v : g v = σ (col vv) := by
      simp [g, hvS, hf1_v, hv3, hσ3]
    have hg_c : g c = σ (col vc) := by simp [g, hc_notin_S, hf1_c]
    exact glue_contra σ hσ1 hσ2 hσ3 g hg_prop hg_fix hg_u hg_v hg_c
  · -- Case 1 & 2: col vv ≠ 3
    by_cases hall : fresh (col vu) ∧ fresh (col vv) ∧ fresh (col vc)
    · let b_fr : Fin G.n → Fin 6 := fun a =>
        if a = u then col vu else if a = v then col vv else col vc
      have hb_fr : ∀ a ∈ U, fresh (b_fr a) := by
        intro a ha
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · simp [b_fr, hall.1]
        · simp [b_fr, huv.symm, hall.2.1]
        · simp [b_fr, huc.symm, hvc.symm, hall.2.2]
      obtain ⟨g, hg_prop, hg_fix, hg_eq⟩ := hall_fresh b_fr hb_fr
      exact glue_contra (Equiv.refl _) rfl rfl rfl g hg_prop hg_fix
        (by simpa [b_fr] using hg_eq u huU)
        (by simpa [b_fr, huv.symm] using hg_eq v hvU)
        (by simpa [b_fr, huc.symm, hvc.symm] using hg_eq c hcU)
    · -- At least one of {vu, vv, vc} is not fresh, so at most two are fresh
      have hperm2 : ∃ σ : Equiv.Perm (Fin 6), σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3 ∧
          (σ (col vu) = 0 ∨ σ (col vu) = 1 ∨ σ (col vu) = 2 ∨ σ (col vu) = 5) ∧
          (σ (col vv) = 0 ∨ σ (col vv) = 1 ∨ σ (col vv) = 2 ∨ σ (col vv) = 5) ∧
          (σ (col vc) = 0 ∨ σ (col vc) = 1 ∨ σ (col vc) = 2 ∨ σ (col vc) = 5) := by
        by_cases hfu : fresh (col vu) <;> by_cases hfv : fresh (col vv) <;> by_cases hfc : fresh (col vc)
        · exact absurd ⟨hfu, hfv, hfc⟩ hall
        · obtain ⟨σ, h1, h2, h3, hu', hv'⟩ := exists_perm_fresh_two (col vu) (col vv) hfu hfv
          have hc12 : col vc = 1 ∨ col vc = 2 := fin6_eq_one_or_two (col vc) hfc hcolc_ne3
          refine ⟨σ, h1, h2, h3, ?_, ?_, ?_⟩
          · rcases hu' with h | h <;> simp [h]
          · rcases hv' with h | h <;> simp [h]
          · rcases hc12 with h | h <;> simp [h, h1, h2]
        · obtain ⟨σ, h1, h2, h3, hu', hc'⟩ := exists_perm_fresh_two (col vu) (col vc) hfu hfc
          have hv12 : col vv = 1 ∨ col vv = 2 := fin6_eq_one_or_two (col vv) hfv hv3
          refine ⟨σ, h1, h2, h3, ?_, ?_, ?_⟩
          · rcases hu' with h | h <;> simp [h]
          · rcases hv12 with h | h <;> simp [h, h1, h2]
          · rcases hc' with h | h <;> simp [h]
        · obtain ⟨σ, h1, h2, h3, hu', _⟩ := exists_perm_fresh_two (col vu) (col vu) hfu hfu
          have hv12 : col vv = 1 ∨ col vv = 2 := fin6_eq_one_or_two (col vv) hfv hv3
          have hc12 : col vc = 1 ∨ col vc = 2 := fin6_eq_one_or_two (col vc) hfc hcolc_ne3
          refine ⟨σ, h1, h2, h3, ?_, ?_, ?_⟩
          · rcases hu' with h | h <;> simp [h]
          · rcases hv12 with h | h <;> simp [h, h1, h2]
          · rcases hc12 with h | h <;> simp [h, h1, h2]
        · obtain ⟨σ, h1, h2, h3, hv', hc'⟩ := exists_perm_fresh_two (col vv) (col vc) hfv hfc
          have hu12 : col vu = 1 ∨ col vu = 2 := fin6_eq_one_or_two (col vu) hfu hcolu_ne3
          refine ⟨σ, h1, h2, h3, ?_, ?_, ?_⟩
          · rcases hu12 with h | h <;> simp [h, h1, h2]
          · rcases hv' with h | h <;> simp [h]
          · rcases hc' with h | h <;> simp [h]
        · obtain ⟨σ, h1, h2, h3, hv', _⟩ := exists_perm_fresh_two (col vv) (col vv) hfv hfv
          have hu12 : col vu = 1 ∨ col vu = 2 := fin6_eq_one_or_two (col vu) hfu hcolu_ne3
          have hc12 : col vc = 1 ∨ col vc = 2 := fin6_eq_one_or_two (col vc) hfc hcolc_ne3
          refine ⟨σ, h1, h2, h3, ?_, ?_, ?_⟩
          · rcases hu12 with h | h <;> simp [h, h1, h2]
          · rcases hv' with h | h <;> simp [h]
          · rcases hc12 with h | h <;> simp [h, h1, h2]
        · obtain ⟨σ, h1, h2, h3, hc', _⟩ := exists_perm_fresh_two (col vc) (col vc) hfc hfc
          have hu12 : col vu = 1 ∨ col vu = 2 := fin6_eq_one_or_two (col vu) hfu hcolu_ne3
          have hv12 : col vv = 1 ∨ col vv = 2 := fin6_eq_one_or_two (col vv) hfv hv3
          refine ⟨σ, h1, h2, h3, ?_, ?_, ?_⟩
          · rcases hu12 with h | h <;> simp [h, h1, h2]
          · rcases hv12 with h | h <;> simp [h, h1, h2]
          · rcases hc' with h | h <;> simp [h]
        · have hu12 : col vu = 1 ∨ col vu = 2 := fin6_eq_one_or_two (col vu) hfu hcolu_ne3
          have hv12 : col vv = 1 ∨ col vv = 2 := fin6_eq_one_or_two (col vv) hfv hv3
          have hc12 : col vc = 1 ∨ col vc = 2 := fin6_eq_one_or_two (col vc) hfc hcolc_ne3
          refine ⟨Equiv.refl _, rfl, rfl, rfl, ?_, ?_, ?_⟩
          · rcases hu12 with h | h <;> simp [h]
          · rcases hv12 with h | h <;> simp [h]
          · rcases hc12 with h | h <;> simp [h]
      obtain ⟨σ, hσ1, hσ2, hσ3, hσu, hσv, hσc⟩ := hperm2
      let b' : Fin G.n → Fin 6 := fun a =>
        if a = u then σ (col vu) else if a = v then σ (col vv) else σ (col vc)
      have hboundary_all : ∀ a ∈ U, ∀ x ∈ C a, ∀ y ∈ D, y ∉ C a →
          G.graph.Adj x y → f y ≠ 0 ∧ f y ≠ b' a := by
        intro a ha x hx y hy hyCa e
        have hyRL := (hC a ha).2.2.2 x hx y hy hyCa e
        refine ⟨?_, ?_⟩
        · rcases Finset.mem_union.mp hyRL with hyR | hyL
          · rcases hfR y hyR with h | h <;> simp [h]
          · rcases hfL y hyL with h | h <;> simp [h]
        · have hb'_cases : b' a = 0 ∨ b' a = 1 ∨ b' a = 2 ∨ b' a = 5 := by
            simp only [U, Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with hau | hav | hac
            · rw [hau]; simpa [b'] using hσu
            · rw [hav]; simpa [b', huv.symm] using hσv
            · rw [hac]; simpa [b', huc.symm, hvc.symm] using hσc
          have hcol_match : (if a = u then col vu else if a = v then col vv else col vc) =
              σ.symm (b' a) := by
            simp only [U, Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with hau | hav | hac
            · rw [hau]; simp [b']
            · rw [hav]; simp [b', huv.symm]
            · rw [hac]; simp [b', huc.symm, hvc.symm]
          rcases hb'_cases with h | h | h | h
          · rw [h]; rcases Finset.mem_union.mp hyRL with hyR | hyL
            · rcases hfR y hyR with h' | h' <;> simp [h']
            · rcases hfL y hyL with h' | h' <;> simp [h']
          · rw [h]
            have hcol1 : (if a = u then col vu else if a = v then col vv else col vc) = 1 := by
              rw [hcol_match, h]; exact (Equiv.symm_apply_eq σ).mpr hσ1.symm
            rcases Finset.mem_union.mp hyRL with hyR | hyL
            · exact absurd e (no_edge_R_if_1 a ha hcol1 x hx y hyR)
            · rcases hfL y hyL with h' | h' <;> simp [h']
          · rw [h]
            have hcol2 : (if a = u then col vu else if a = v then col vv else col vc) = 2 := by
              rw [hcol_match, h]; exact (Equiv.symm_apply_eq σ).mpr hσ2.symm
            rcases Finset.mem_union.mp hyRL with hyR | hyL
            · rcases hfR y hyR with h' | h' <;> simp [h']
            · by_cases hyt : y = t
              · subst hyt; simp [hffix.2.2.2]
              · exact absurd e (no_edge_Lminus_if_2 a ha hcol2 x hx y (Finset.mem_sdiff.mpr ⟨hyL, by simp [hyt]⟩))
          · rw [h]; rcases Finset.mem_union.mp hyRL with hyR | hyL
            · rcases hfR y hyR with h' | h' <;> simp [h']
            · rcases hfL y hyL with h' | h' <;> simp [h']
      obtain ⟨g, hg_prop, hg_in, hg_out⟩ := repaint_gate_blocks G D U C f b' hf
        (fun a ha => Finset.Subset.trans (hC a ha).2.1 Finset.sdiff_subset)
        hCsep hboundary_all
      have hg_fix : fixed g := by
        have hnotin_U_of_RL : ∀ y ∈ R ∪ L, ∀ a ∈ U, y ∉ C a := fun y hy a ha hyC =>
          (Finset.mem_sdiff.mp ((hC a ha).2.1 hyC)).2 hy
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hg_out p (hnotin_U_of_RL p (Finset.mem_union_left _ hpR)), hffix.1]
        · rw [hg_out q (hnotin_U_of_RL q (Finset.mem_union_left _ hqR)), hffix.2.1]
        · rw [hg_out z (hnotin_U_of_RL z (Finset.mem_union_right _ hzL)), hffix.2.2.1]
        · rw [hg_out t (hnotin_U_of_RL t (Finset.mem_union_right _ htL)), hffix.2.2.2]
      have hg_u : g u = σ (col vu) := by
        rw [hg_in u huU u huC, hfU u huU, Equiv.swap_apply_left]; simp [b']
      have hg_v : g v = σ (col vv) := by
        rw [hg_in v hvU v hvC, hfU v hvU, Equiv.swap_apply_left]; simp [b', huv.symm]
      have hg_c : g c = σ (col vc) := by
        rw [hg_in c hcU c hcC, hfU c hcU, Equiv.swap_apply_left]; simp [b', huc.symm, hvc.symm]
      exact glue_contra σ hσ1 hσ2 hσ3 g hg_prop hg_fix hg_u hg_v hg_c
end PaperFour.SeparatorThreeBlockGateClose

#print axioms PaperFour.SeparatorThreeBlockGateClose.separator_three_block_gate_close
