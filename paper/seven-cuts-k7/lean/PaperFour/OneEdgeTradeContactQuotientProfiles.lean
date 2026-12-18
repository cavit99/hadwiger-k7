import PaperFour.FixedContract
import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.IntervalSwap
import PaperFour.Glue

namespace PaperFour.OneEdgeTradeContactQuotientProfiles
open C21 C21.Graph Finset
open scoped Classical
private theorem trade_normalize (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) :
    ∃ e : Equiv.Perm (Fin 6), e a = 1 ∧ e b = 2 ∧ (e c = 2 ∨ e c = 3) := by
  let u := Equiv.swap a 1
  let v := Equiv.swap (u b) 2
  let e := u.trans v
  have hua : u a = 1 := Equiv.swap_apply_left _ _
  have hub : u b ≠ 1 := fun h => hab (u.injective (hua.trans h.symm))
  have hea : e a = 1 := by
    change v (u a) = 1
    rw [hua]
    exact Equiv.swap_apply_of_ne_of_ne hub.symm (by decide)
  have heb : e b = 2 := Equiv.swap_apply_left _ _
  by_cases hcb : c = b
  · exact ⟨e, hea, heb, Or.inl (hcb ▸ heb)⟩
  · have hca : e c ≠ 1 := fun h => hac (e.injective (hea.trans h.symm))
    have hcc : e c ≠ 2 := fun h => hcb (e.injective (h.trans heb.symm))
    refine ⟨e.trans (Equiv.swap (e c) 3), ?_, ?_, Or.inr ?_⟩
    · change Equiv.swap (e c) 3 (e a) = 1
      rw [hea]
      exact Equiv.swap_apply_of_ne_of_ne hca.symm (by decide)
    · change Equiv.swap (e c) 3 (e b) = 2
      rw [heb]
      exact Equiv.swap_apply_of_ne_of_ne hcc.symm (by decide)
    · exact Equiv.swap_apply_left _ _

private theorem trade_relabel {V : Type} [DecidableEq V] (U P : Finset V)
    (b : V → Fin 6) (s : Fin 6) (hs : s = 2 ∨ s = 3) (hU : U.card = 3)
    (hP : ∀ a ∈ P.image b, a = 1 ∨ a = 2 ∨ a = s)
    (hbad : ¬ (Set.InjOn b (↑U : Set V) ∧ Disjoint (U.image b) (P.image b))) :
    ∃ k : Fin 6 → Fin 6,
      (∀ a ∈ P.image b, k a = a) ∧
      Set.InjOn k (↑((U ∪ P).image b) : Set (Fin 6)) ∧
      ∀ x ∈ U ∪ P, k (b x) = 0 ∨ k (b x) = 5 ∨
        k (b x) = 1 ∨ k (b x) = 2 ∨ k (b x) = s := by
  classical
  let F := U.image b \ P.image b
  have hsub : F ⊆ U.image b := fun x hx => (mem_sdiff.mp hx).1
  have hsmall : F.card ≤ 2 := by
    by_contra! h
    have h₁ := card_le_card hsub
    have h₂ : (U.image b).card ≤ U.card := card_image_le
    have he : (U.image b).card = U.card := by omega
    have hf : F = U.image b := Finset.eq_of_subset_of_card_le hsub (by omega)
    apply hbad
    refine ⟨Finset.card_image_iff.mp he, Finset.disjoint_left.mpr ?_⟩
    intro x hx hy
    have hxF : x ∈ F := hf.symm ▸ hx
    exact (mem_sdiff.mp hxF).2 hy
  let a : Fin 6 := if h : F.Nonempty then Classical.choose h else 0
  have ha : ∀ x ∈ F, a ∈ F := by
    intro x hx
    have h : F.Nonempty := ⟨x, hx⟩
    simpa only [a, dif_pos h] using (Classical.choose_spec h)
  let k : Fin 6 → Fin 6 := fun x => if x ∈ F then if x = a then 0 else 5 else x
  have hfix : ∀ x ∈ P.image b, k x = x := by
    intro x hx
    have hn : x ∉ F := fun h => (mem_sdiff.mp h).2 hx
    simp [k, hn]
  have kzero : ∀ x ∈ F, x = a → k x = 0 := by
    intro x hx h
    simp only [k, if_pos hx, if_pos h]
  have kfive : ∀ x ∈ F, x ≠ a → k x = 5 := by
    intro x hx h
    simp only [k, if_pos hx, if_neg h]
  have hfresh : ∀ x ∈ F, k x = 0 ∨ k x = 5 := by
    intro x hx
    by_cases h : x = a
    · exact Or.inl (kzero x hx h)
    · exact Or.inr (kfive x hx h)
  have hpal : ∀ x ∈ (U ∪ P).image b, x ∉ F → x ∈ P.image b := by
    intro x hx hn
    rw [image_union] at hx
    rcases mem_union.mp hx with hx | hx
    · by_contra hp
      exact hn (mem_sdiff.mpr ⟨hx, hp⟩)
    · exact hx
  have h05 : ∀ x ∈ P.image b, x ≠ 0 ∧ x ≠ 5 := by
    intro x hx
    rcases hP x hx with h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · rcases hs with hs | hs <;> rw [h, hs] <;> decide
  have hmixed : ∀ x ∈ F, ∀ y ∈ P.image b, k x ≠ k y := by
    intro x hx y hy
    rw [hfix y hy]
    rcases hfresh x hx with h | h
    · rw [h]; exact (h05 y hy).1.symm
    · rw [h]; exact (h05 y hy).2.symm
  refine ⟨k, hfix, ?_, ?_⟩
  · intro x hx y hy he
    change x ∈ (U ∪ P).image b at hx
    change y ∈ (U ∪ P).image b at hy
    by_cases hxF : x ∈ F <;> by_cases hyF : y ∈ F
    · by_contra hxy
      have hxa : x = a ∨ y = a := by
        by_contra h
        have hxne : x ≠ a := fun e => h (Or.inl e)
        have hyne : y ≠ a := fun e => h (Or.inr e)
        have htr : ({a,x,y} : Finset (Fin 6)) ⊆ F := by
          intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with h | h | h
          · exact h.symm ▸ ha x hxF
          · exact h.symm ▸ hxF
          · exact h.symm ▸ hyF
        have h1 : a ∉ ({x,y} : Finset (Fin 6)) := by simp [hxne.symm, hyne.symm]
        have h2 : x ∉ ({y} : Finset (Fin 6)) := by simpa using hxy
        have hc : ({a,x,y} : Finset (Fin 6)).card = 3 := by
          rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
          simp
        have hh := card_le_card htr
        omega
      have hne : (0 : Fin 6) ≠ 5 := by decide
      rcases hxa with h | h
      · have hn : y ≠ a := fun hy => hxy (h.trans hy.symm)
        exact hne ((kzero x hxF h).symm.trans (he.trans (kfive y hyF hn)))
      · have hn : x ≠ a := fun hx => hxy (hx.trans h.symm)
        exact hne ((kzero y hyF h).symm.trans (he.symm.trans (kfive x hxF hn)))
    · exact False.elim (hmixed x hxF y (hpal y hy hyF) he)
    · exact False.elim (hmixed y hyF x (hpal x hx hxF) he.symm)
    · simpa only [hfix x (hpal x hx hxF), hfix y (hpal y hy hyF)] using he
  · intro x hx
    by_cases h : b x ∈ F
    · rcases hfresh (b x) h with hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
    · have hp := hpal (b x) (mem_image_of_mem b hx) h
      rw [hfix _ hp]
      exact Or.inr (Or.inr (hP _ hp))
private theorem trade_residual_owners {V : Type} [DecidableEq V] (H : SimpleGraph V)
    (U N : Finset V) (hUN : U ⊆ N) :
    ∃ m : V → V,
      (∀ x ∈ N, m x ∈ N ∧ m (m x) = m x) ∧
      (∀ x ∈ U, m x ∈ U) ∧
      (∀ x y, Within H (fun v => v ∈ N) x y → m x = m y) ∧
      ∀ x ∈ N, ∀ y ∈ N, m x = m y →
        Within H (fun v => v ∈ N ∧ m v = m x) x y := by
  classical
  let S (E : Finset V) (x : V) := E.filter (fun y => Within H (fun v => v ∈ N) x y)
  let J (x : V) := if (S U x).Nonempty then S U x else S N x
  let pick (E : Finset V) (x : V) := if h : E.Nonempty then Classical.choose h else x
  let m (x : V) := pick (J x) x
  have hS : ∀ E x y, Within H (fun v => v ∈ N) x y → S E x = S E y := by
    intro E x y w
    apply Finset.ext
    intro z
    simp only [S, mem_filter]
    exact ⟨fun ⟨hz, p⟩ => ⟨hz, w.reverse.trans p⟩,
      fun ⟨hz, p⟩ => ⟨hz, w.trans p⟩⟩
  have hJ : ∀ x ∈ N, (J x).Nonempty := by
    intro x hx
    by_cases h : (S U x).Nonempty
    · simpa only [J, if_pos h] using h
    · have hn : (S N x).Nonempty := ⟨x, mem_filter.mpr ⟨hx, Within.refl hx⟩⟩
      simpa only [J, if_neg h] using hn
  have hmem : ∀ x ∈ N, m x ∈ J x := by
    intro x hx
    have h := hJ x hx
    simpa only [m, pick, dite_eq_left h] using (Classical.choose_spec h)
  have hreach : ∀ x ∈ N, Within H (fun v => v ∈ N) x (m x) := by
    intro x hx
    have hm := hmem x hx
    by_cases h : (S U x).Nonempty
    · have hm' : m x ∈ S U x := by simpa only [J, if_pos h] using hm
      exact (mem_filter.mp hm').2
    · have hm' : m x ∈ S N x := by simpa only [J, if_neg h] using hm
      exact (mem_filter.mp hm').2
  have hconst : ∀ x y, Within H (fun v => v ∈ N) x y → m x = m y := by
    intro x y w
    have he : J x = J y := by
      simp only [J, hS U x y w, hS N x y w]
    change pick (J x) x = pick (J y) y
    rw [he]
    simp only [pick, dite_eq_left (hJ y w.finish)]
  have hlift : ∀ {x y}, Within H (fun v => v ∈ N) x y →
      Within H (fun v => v ∈ N ∧ m v = m x) x y := by
    intro x y w
    induction w with
    | refl hx => exact Within.refl ⟨hx, rfl⟩
    | step p adj hz ih =>
        exact ih.step adj ⟨hz, (hconst _ _ (p.step adj hz)).symm⟩
  refine ⟨m, ?_, ?_, hconst, ?_⟩
  · intro x hx
    have w := hreach x hx
    exact ⟨w.finish, (hconst _ _ w).symm⟩
  · intro x hx
    have h : (S U x).Nonempty := ⟨x, mem_filter.mpr ⟨hx, Within.refl (hUN hx)⟩⟩
    have hm : m x ∈ S U x := by simpa only [J, if_pos h] using hmem x (hUN hx)
    exact (mem_filter.mp hm).1
  · intro x hx y hy he
    have w := (hreach y hy).reverse
    rw [← he] at w
    exact hlift ((hreach x hx).trans w)
private theorem trade_repaint (G : Graph) (D C R : Finset (Fin G.n))
    (z t : Fin G.n) (f g : Fin G.n → Fin 6) (s : Fin 6) (l : Fin G.n → Fin 6) :
    let N := D \ (C ∪ R ∪ {z})
    (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → f x ≠ f y) →
    (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y) →
    (∀ x ∈ D, f x = g x ∨ f x = Equiv.swap (2 : Fin 6) 3 (g x)) →
    (∀ x ∈ C, g x = 1 ∨ g x = 4) →
    (∀ x ∈ R, g x = 3 ∨ g x = 4) →
    g z = 2 → f z = 2 → g t = 3 → f t = 2 → t ∈ R →
    (s = 2 ∨ s = 3) →
    (∀ x ∈ N, l x = 0 ∨ l x = 5 ∨ l x = 1 ∨ l x = 2 ∨ l x = s) →
    (∀ x ∈ N, ∀ y ∈ N, G.graph.Adj x y → l x = l y) →
    (∀ x ∈ N, ∀ y ∈ C, G.graph.Adj x y → l x ≠ 1) →
    (∀ x ∈ N, ∀ y ∈ R, G.graph.Adj x y → l x ≠ s) →
    (∀ x ∈ N, G.graph.Adj x z → l x ≠ 2) →
    ∃ d : Fin G.n → Fin 6,
      (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → d x ≠ d y) ∧
      (∀ x ∈ N, g x = 0 → d x = l x) ∧
      (∀ x ∈ D, x ∈ C → g x = 1 → d x = 1) ∧ d z = 2 ∧ d t = s := by
  classical
  dsimp only
  intro hf hg hfg hgC hgR hgz hfz hgt hft htR hs hl hlconst hlC hlR hlz
  let N := D \ (C ∪ R ∪ {z})
  let c := if s = 2 then f else g
  have hc : ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → c x ≠ c y := by
    by_cases h : s = 2
    · simpa only [c, if_pos h] using hf
    · simpa only [c, if_neg h] using hg
  have hfixed : ∀ x ∈ D, ∀ a : Fin 6, a ≠ 2 → a ≠ 3 → g x = a → c x = a := by
    intro x hx a ha₂ ha₃ hga
    by_cases h : s = 2
    · rcases hfg x hx with he | he
      · simpa only [c, if_pos h, hga] using he
      · simpa only [c, if_pos h, hga, Equiv.swap_apply_of_ne_of_ne ha₂ ha₃] using he
    · simpa only [c, if_neg h] using hga
  have hcz : c z = 2 := by
    by_cases h : s = 2 <;> simp [c, h, hfz, hgz]
  have hct : c t = s := by
    by_cases h : s = 2
    · simp [c, h, hft]
    · simpa only [c, if_neg h, hs.resolve_left h] using hgt
  have hcR : ∀ y ∈ D, y ∈ R → c y = s ∨ c y = 4 ∨ (s = 2 ∧ c y = 3) := by
    intro y hy hr
    rcases hgR y hr with he | he
    · by_cases h : s = 2
      · rcases hfg y hy with h' | h'
        · exact Or.inr (Or.inr ⟨h, by simpa only [c, if_pos h, he] using h'⟩)
        · exact Or.inl (by
            simpa only [c, if_pos h, h, he, Equiv.swap_apply_right] using h')
      · exact Or.inl (by simpa only [c, if_neg h, hs.resolve_left h] using he)
    · exact Or.inr (Or.inl (hfixed y hy 4 (by decide) (by decide) he))
  have hno4 : ∀ x ∈ N, l x ≠ 4 := by
    intro x hx he
    have h := hl x hx
    rw [he] at h
    rcases hs with hs | hs
    · rw [hs] at h
      exact (by decide : ¬ ((4 : Fin 6) = 0 ∨ 4 = (5 : Fin 6) ∨
        4 = (1 : Fin 6) ∨ 4 = (2 : Fin 6) ∨ 4 = (2 : Fin 6))) h
    · rw [hs] at h
      exact (by decide : ¬ ((4 : Fin 6) = 0 ∨ 4 = (5 : Fin 6) ∨
        4 = (1 : Fin 6) ∨ 4 = (2 : Fin 6) ∨ 4 = (3 : Fin 6))) h
  have hno3 : s = 2 → ∀ x ∈ N, l x ≠ 3 := by
    intro he x hx hx'
    have h := hl x hx
    rw [he, hx'] at h
    exact (by decide : ¬ ((3 : Fin 6) = 0 ∨ 3 = (5 : Fin 6) ∨
      3 = (1 : Fin 6) ∨ 3 = (2 : Fin 6) ∨ 3 = (2 : Fin 6))) h
  have hmiss : ∀ x ∈ N, ∀ y ∈ D, y ∉ N → G.graph.Adj x y →
      c y ≠ 0 ∧ c y ≠ l x := by
    intro x hx y hy hn adj
    have h : y ∈ C ∪ R ∪ {z} := by
      by_contra h'
      exact hn (mem_sdiff.mpr ⟨hy, h'⟩)
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with hyC | hyR
      · rcases hgC y hyC with he | he
        · rw [hfixed y hy 1 (by decide) (by decide) he]
          exact ⟨by decide, (hlC x hx y hyC adj).symm⟩
        · rw [hfixed y hy 4 (by decide) (by decide) he]
          exact ⟨by decide, (hno4 x hx).symm⟩
      · rcases hcR y hy hyR with he | he | ⟨hs', he⟩
        · rw [he]
          refine ⟨?_, (hlR x hx y hyR adj).symm⟩
          rcases hs with e | e <;> rw [e] <;> decide
        · rw [he]
          exact ⟨by decide, (hno4 x hx).symm⟩
        · rw [he]
          exact ⟨by decide, (hno3 hs' x hx).symm⟩
    · have e : y = z := mem_singleton.mp h
      subst y
      rw [hcz]
      exact ⟨by decide, (hlz x hx adj).symm⟩
  let d (x : Fin G.n) := if x ∈ N then Equiv.swap (0 : Fin 6) (l x) (c x) else c x
  have hdN : ∀ x ∈ N, d x = Equiv.swap (0 : Fin 6) (l x) (c x) := by
    intro x hx
    simp only [d, if_pos hx]
  have hdO : ∀ x ∉ N, d x = c x := by
    intro x hx
    simp only [d, if_neg hx]
  have hcross : ∀ x ∈ N, ∀ y ∈ D, y ∉ N → G.graph.Adj x y → d x ≠ d y := by
    intro x hx y hy hn adj he
    obtain ⟨h0, h1⟩ := hmiss x hx y hy hn adj
    apply hc x (mem_sdiff.mp hx).1 y hy adj
    apply (Equiv.swap (0 : Fin 6) (l x)).injective
    rw [← hdN x hx, Equiv.swap_apply_of_ne_of_ne h0 h1, ← hdO y hn]
    exact he
  refine ⟨d, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy adj
    by_cases hxn : x ∈ N <;> by_cases hyn : y ∈ N
    · rw [hdN x hxn, hdN y hyn, ← hlconst x hxn y hyn adj]
      exact fun h => hc x hx y hy adj ((Equiv.swap (0 : Fin 6) (l x)).injective h)
    · exact hcross x hxn y hy hyn adj
    · exact (hcross y hyn x hx hxn adj.symm).symm
    · rw [hdO x hxn, hdO y hyn]
      exact hc x hx y hy adj
  · intro x hx hgx
    rw [hdN x hx, hfixed x (mem_sdiff.mp hx).1 0 (by decide) (by decide) hgx]
    exact Equiv.swap_apply_left _ _
  · intro x hx hxc hgx
    have hn : x ∉ N := fun h => (mem_sdiff.mp h).2 (by simp [hxc])
    exact (hdO x hn).trans (hfixed x hx 1 (by decide) (by decide) hgx)
  · have hn : z ∉ N := fun h => (mem_sdiff.mp h).2 (by simp)
    exact (hdO z hn).trans hcz
  · have hn : t ∉ N := fun h => (mem_sdiff.mp h).2 (by simp [htR])
    exact (hdO t hn).trans hct
theorem one_edge_trade_contact_quotient_profiles : ∀ (G : Graph) (T A B U C R : Finset (Fin G.n)) (p q z t : Fin G.n) (f g : Fin G.n → Fin 6), let D := A ∪ T; let N := D \ (C ∪ R ∪ {z}); let proper := fun (E : Finset (Fin G.n)) (d : Fin G.n → Fin 6) => ∀ a ∈ E ∪ T, ∀ b ∈ E ∪ T, G.graph.Adj a b → d a ≠ d b; let conn := fun (J : Finset (Fin G.n)) => ∀ a ∈ J, ∀ b ∈ J, Within G.graph (fun v => v ∈ J) a b; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → [p,q,z,t].Nodup → T = U ∪ {p,q,z,t} → Disjoint U {p,q,z,t} → U.card = 3 → proper A f → proper A g → (∀ u ∈ U, g u = 0) → g p = 1 → g q = 1 → g z = 2 → g t = 3 → f z = 2 → f t = 2 → (∀ w ∈ D, f w = g w ∨ f w = Equiv.swap (2 : Fin 6) 3 (g w)) → C ∪ R ⊆ D → C ∩ T = {p,q} → R ∩ T = {t} → Disjoint C R → conn C → conn R → (∀ w ∈ C, g w = 1 ∨ g w = 4) → (∀ w ∈ R, g w = 3 ∨ g w = 4) → G.graph.Adj p z → (∃ a ∈ C, ∃ b ∈ R, G.graph.Adj a b) → (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ Within G.graph (fun w => w ∈ N) u v) ∧ ∃ b : Fin G.n → Fin 6, proper B b ∧ b p = 1 ∧ b q = 1 ∧ b z = 2 ∧ (b t = 2 ∨ b t = 3) ∧ Set.InjOn b (↑U : Set (Fin G.n)) ∧ Disjoint (U.image b) (({p,q,z,t} : Finset (Fin G.n)).image b) := by
  classical
  intro G T A B U C R p q z t f g
  dsimp only
  intro hcrit hsep hTiff hnod hT hUP hU hf hg hgU hgp hgq hgz hgt hfz hft
    hfg hCRD hCT hRT hCR hconnC hconnR hgC hgR hpzEdge hCREdge
  let V := Fin G.n
  let P : Finset V := {p,q,z,t}
  let D := A ∪ T
  let N := D \ (C ∪ R ∪ {z})
  have hTP : T = U ∪ P := hT
  have hne : p ≠ q ∧ p ≠ z ∧ p ≠ t ∧ q ≠ z ∧ q ≠ t ∧ z ≠ t := by
    simpa [List.nodup_cons, not_or, and_assoc] using hnod
  obtain ⟨hpq, hpz, hpt, hqz, hqt, hzt⟩ := hne
  have hPcases : ∀ x ∈ P, x = p ∨ x = q ∨ x = z ∨ x = t := by
    intro x hx
    simpa only [P, mem_insert, mem_singleton] using hx
  have hPT : P ⊆ T := by
    intro x hx
    rw [hTP]
    exact mem_union.mpr (Or.inr hx)
  have hUT : U ⊆ T := by
    intro x hx
    rw [hTP]
    exact mem_union.mpr (Or.inl hx)
  have hpT : p ∈ T := hPT (by simp [P])
  have hqT : q ∈ T := hPT (by simp [P])
  have hzT : z ∈ T := hPT (by simp [P])
  have htT : t ∈ T := hPT (by simp [P])
  have hTD : T ⊆ D := fun _ hx => mem_union.mpr (Or.inr hx)
  have hCD : C ⊆ D := fun _ hx => hCRD (mem_union.mpr (Or.inl hx))
  have hRD : R ⊆ D := fun _ hx => hCRD (mem_union.mpr (Or.inr hx))
  have hcp : p ∈ C := by
    have hp : p ∈ C ∩ T := by rw [hCT]; simp
    exact (mem_inter.mp hp).1
  have hcq : q ∈ C := by
    have hq : q ∈ C ∩ T := by rw [hCT]; simp
    exact (mem_inter.mp hq).1
  have hrt : t ∈ R := by
    have ht : t ∈ R ∩ T := by rw [hRT]; simp
    exact (mem_inter.mp ht).1
  have hctag : ∀ x ∈ C, x ∈ T → x = p ∨ x = q := by
    intro x hx ht
    have hm : x ∈ C ∩ T := mem_inter.mpr ⟨hx, ht⟩
    simpa only [hCT, mem_insert, mem_singleton] using hm
  have hrtag : ∀ x ∈ R, x ∈ T → x = t := by
    intro x hx ht
    have hm : x ∈ R ∩ T := mem_inter.mpr ⟨hx, ht⟩
    simpa only [hRT, mem_singleton] using hm
  have hzC : z ∉ C := fun h => (hctag z h hzT).elim hpz.symm hqz.symm
  have hzR : z ∉ R := fun h => hzt (hrtag z h hzT)
  have hNC : ∀ x ∈ N, x ∉ C := by
    intro x hx hc
    exact (mem_sdiff.mp hx).2 (by simp [hc])
  have hNR : ∀ x ∈ N, x ∉ R := by
    intro x hx hr
    exact (mem_sdiff.mp hx).2 (by simp [hr])
  have hNz : ∀ x ∈ N, x ≠ z := by
    intro x hx e
    exact (mem_sdiff.mp hx).2 (by simp [e])
  have hpN : p ∉ N := fun hx => hNC p hx hcp
  have htN : t ∉ N := fun hx => hNR t hx hrt
  have hzN : z ∉ N := fun hx => hNz z hx rfl
  have hND : N ⊆ D := fun _ hx => (mem_sdiff.mp hx).1
  have hUN : U ⊆ N := by
    intro x hx
    have hnP : x ∉ P := fun hh => Finset.disjoint_left.mp hUP hx hh
    have hxc : x ∉ C := by
      intro h
      apply hnP
      rcases hctag x h (hUT hx) with e | e <;> simp [P, e]
    have hxr : x ∉ R := by
      intro h
      exact hnP (by simp [P, hrtag x h (hUT hx)])
    have hxz : x ≠ z := fun e => hnP (by simp [P, e])
    exact mem_sdiff.mpr ⟨hTD (hUT hx), by simp [hxc, hxr, hxz]⟩
  have hsplit : ∀ x ∈ D, x ∈ C ∨ x ∈ R ∨ x = z ∨ x ∈ N := by
    intro x hx
    by_cases hc : x ∈ C
    · exact Or.inl hc
    by_cases hr : x ∈ R
    · exact Or.inr (Or.inl hr)
    by_cases hz : x = z
    · exact Or.inr (Or.inr (Or.inl hz))
    exact Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨hx, by simp [hc, hr, hz]⟩)))
  obtain ⟨m, hmN, hmU, hmconst, hmconn⟩ := trade_residual_owners G.graph U N hUN
  let r (x : V) := if x ∈ C then p else if x ∈ R then t else if x = z then z else m x
  let M (i : V) := D.filter (fun x => r x = i)
  have hmemM (i x : V) : x ∈ M i ↔ x ∈ D ∧ r x = i := mem_filter
  have hrC : ∀ x ∈ C, r x = p := by intro x hx; simp [r, hx]
  have hrR : ∀ x ∈ R, r x = t := by
    intro x hx
    have h : x ∉ C := fun hc => Finset.disjoint_left.mp hCR hc hx
    simp [r, h, hx]
  have hrz : r z = z := by simp [r, hzC, hzR]
  have hrN : ∀ x ∈ N, r x = m x := by
    intro x hx
    simp [r, hNC x hx, hNR x hx, hNz x hx]
  have hrp := hrC p hcp
  have hrq := hrC q hcq
  have hrt' := hrR t hrt
  have hrU : ∀ x ∈ U, r x ∈ U ∧ r (r x) = r x := by
    intro x hx
    have hn := hUN hx
    rw [hrN x hn]
    exact ⟨hmU x hx, (hrN _ (hmN x hn).1).trans (hmN x hn).2⟩
  have hMp : M p = C := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      obtain ⟨hd, he⟩ := (hmemM _ _).mp hx
      rcases hsplit x hd with hc | hr | e | hn
      · exact hc
      · exact False.elim (hpt (he.symm.trans (hrR x hr)))
      · subst x
        exact False.elim (hpz (he.symm.trans hrz))
      · exact False.elim (hpN (((hrN x hn).symm.trans he) ▸ (hmN x hn).1))
    · intro hx
      exact (hmemM _ _).mpr ⟨hCD hx, hrC x hx⟩
  have hMt : M t = R := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      obtain ⟨hd, he⟩ := (hmemM _ _).mp hx
      rcases hsplit x hd with hc | hr | e | hn
      · exact False.elim (hpt ((hrC x hc).symm.trans he))
      · exact hr
      · subst x
        exact False.elim (hzt (hrz.symm.trans he))
      · exact False.elim (htN (((hrN x hn).symm.trans he) ▸ (hmN x hn).1))
    · intro hx
      exact (hmemM _ _).mpr ⟨hRD hx, hrR x hx⟩
  have hMz : M z = {z} := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      obtain ⟨hd, he⟩ := (hmemM _ _).mp hx
      rcases hsplit x hd with hc | hr | e | hn
      · exact False.elim (hpz ((hrC x hc).symm.trans he))
      · exact False.elim (hzt (he.symm.trans (hrR x hr)))
      · exact mem_singleton.mpr e
      · exact False.elim (hzN (((hrN x hn).symm.trans he) ▸ (hmN x hn).1))
    · intro hx
      have e := mem_singleton.mp hx
      subst x
      exact (hmemM _ _).mpr ⟨hTD hzT, hrz⟩
  have hMres : ∀ i ∈ N, ∀ x ∈ M i, x ∈ N ∧ m x = i := by
    intro i hi x hx
    obtain ⟨hd, he⟩ := (hmemM _ _).mp hx
    rcases hsplit x hd with hc | hr | e | hn
    · exact False.elim (hpN ((he.symm.trans (hrC x hc)) ▸ hi))
    · exact False.elim (htN ((he.symm.trans (hrR x hr)) ▸ hi))
    · subst x
      exact False.elim (hzN ((he.symm.trans hrz) ▸ hi))
    · exact ⟨hn, (hrN x hn).symm.trans he⟩
  have hTcases : ∀ x ∈ T, x ∈ U ∨ x = p ∨ x = q ∨ x = z ∨ x = t := by
    intro x hx
    rw [hTP] at hx
    exact (mem_union.mp hx).imp id (hPcases x)
  have hrT : ∀ x ∈ T, r x ∈ T ∧ r (r x) = r x := by
    intro x hx
    rcases hTcases x hx with hu | e | e | e | e
    · exact ⟨hUT (hrU x hu).1, (hrU x hu).2⟩
    · subst x; rw [hrp]; exact ⟨hpT, hrp⟩
    · subst x; rw [hrq]; exact ⟨hpT, hrp⟩
    · subst x; rw [hrz]; exact ⟨hzT, hrz⟩
    · subst x; rw [hrt']; exact ⟨htT, hrt'⟩
  have hrP : ∀ x ∈ P, r x = p ∨ r x = t ∨ r x = z := by
    intro x hx
    rcases hPcases x hx with e | e | e | e
    · subst x; exact Or.inl hrp
    · subst x; exact Or.inl hrq
    · subst x; exact Or.inr (Or.inr hrz)
    · subst x; exact Or.inr (Or.inl hrt')
  have hconnM : ∀ i ∈ T.image r, ∀ x ∈ M i, ∀ y ∈ M i,
      Within G.graph (fun v => v ∈ M i) x y := by
    intro i hi
    obtain ⟨a, ha, e⟩ := mem_image.mp hi
    rw [← e]
    rw [hTP] at ha
    rcases mem_union.mp ha with hu | hp
    · have hn := hUN (hrU a hu).1
      intro x hx y hy
      obtain ⟨hxN, ex⟩ := hMres (r a) hn x hx
      obtain ⟨hyN, ey⟩ := hMres (r a) hn y hy
      exact (hmconn x hxN y hyN (ex.trans ey.symm)).mono
        (fun v hv => (hmemM _ _).mpr
          ⟨hND hv.1, (hrN v hv.1).trans (hv.2.trans ex)⟩)
    · rcases hrP a hp with h | h | h
      · rw [h, hMp]; exact hconnC
      · rw [h, hMt]; exact hconnR
      · rw [h, hMz]
        intro x hx y hy
        rw [mem_singleton.mp hx, mem_singleton.mp hy]
        exact Within.refl (mem_singleton.mpr rfl)
  let tag : V → Fin 6 := fun i => if i = p then 1 else if i = t then 3 else if i = z then 2 else 0
  have htag : ∀ x ∈ T, g x = tag (r x) := by
    intro x hx
    rcases hTcases x hx with hu | e | e | e | e
    · have hn := hUN (hrU x hu).1
      have hp : r x ≠ p := fun h => hpN (h ▸ hn)
      have ht : r x ≠ t := fun h => htN (h ▸ hn)
      simp [tag, hp, ht, hNz _ hn, hgU x hu]
    · subst x; simp [tag, hrp, hgp]
    · subst x; simp [tag, hrq, hgq]
    · subst x; simp [tag, hrz, hgz, hpz.symm, hzt]
    · subst x; simp [tag, hrt', hgt, hpt.symm]
  have hMdata : ∀ i ∈ T.image r, M i ⊆ A ∪ T ∧
      (∀ x ∈ T, x ∈ M i ↔ r x = i) ∧
      (∀ x ∈ M i, ∀ y ∈ M i, Within G.graph (fun v => v ∈ M i) x y) ∧
      G.graph.IsIndepSet ↑(M i ∩ T) := by
    intro i hi
    refine ⟨fun x hx => ((hmemM _ _).mp hx).1, ?_, hconnM i hi, ?_⟩
    · intro x hx
      exact ⟨fun h => ((hmemM _ _).mp h).2, fun h => (hmemM _ _).mpr ⟨hTD hx, h⟩⟩
    · intro x hx y hy _ adj
      have xx : x ∈ M i ∩ T := hx
      have yy : y ∈ M i ∩ T := hy
      obtain ⟨hxM, hxT⟩ := mem_inter.mp xx
      obtain ⟨hyM, hyT⟩ := mem_inter.mp yy
      apply hg x (hTD hxT) y (hTD hyT) adj
      rw [htag x hxT, htag y hyT, ((hmemM _ _).mp hxM).2, ((hmemM _ _).mp hyM).2]
  have hMd : ∀ i ∈ T.image r, ∀ j ∈ T.image r, i ≠ j → Disjoint (M i) (M j) := by
    intro i _ j _ hn
    exact Finset.disjoint_left.mpr (fun _ hx hy =>
      hn (((hmemM _ _).mp hx).2.symm.trans ((hmemM _ _).mp hy).2))
  have hA : A.Nonempty := by
    by_contra hn
    have hall : ∀ x ∈ C, g x = 1 := by
      intro x hx
      have ht : x ∈ T := (mem_union.mp (hCD hx)).resolve_left (fun ha => hn ⟨x, ha⟩)
      rcases hctag x hx ht with e | e
      · rw [e]; exact hgp
      · rw [e]; exact hgq
    have hpathEq : ∀ {x y}, Within G.graph (fun v => v ∈ C) x y → x = y := by
      intro x y w
      cases w with
      | refl => rfl
      | step w adj hz =>
          exact False.elim (hg _ (hCD w.finish) _ (hCD hz) adj
            ((hall _ w.finish).trans (hall _ hz).symm))
    exact hpq (hpathEq (hconnC p hcp q hcq))
  have hABT : Disjoint A (B ∪ T) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    rcases mem_union.mp h with hb | ht
    · exact Finset.disjoint_left.mp hsep.1 hx hb
    · exact ((hTiff x).mp ht).1 hx
  have hBT : Disjoint B T := Finset.disjoint_left.mpr
    (fun x hb ht => ((hTiff x).mp ht).2 hb)
  have hRTsub : T.image r ⊆ T := by
    intro i hi
    obtain ⟨x, hx, e⟩ := mem_image.mp hi
    rw [← e]
    exact (hrT x hx).1
  have hRfix : ∀ i ∈ T.image r, r i = i := by
    intro i hi
    obtain ⟨x, hx, e⟩ := mem_image.mp hi
    rw [← e]
    exact (hrT x hx).2
  obtain ⟨b₀, hb₀, heq₀, hcontact₀⟩ :=
    RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G A B T (T.image r) r M hcrit hABT hBT hA hRTsub
      (fun x hx => mem_image_of_mem r hx) hRfix hMdata hMd
  have hpM : p ∈ M (r p) := by simpa only [hrp, hMp] using hcp
  have hzM : z ∈ M (r z) := by simp [hrz, hMz]
  have hpzb : b₀ p ≠ b₀ z :=
    hcontact₀ p hpT z hzT (by simpa only [hrp, hrz] using hpz)
      ⟨p, hpM, z, hzM, hpzEdge⟩
  have hptb : b₀ p ≠ b₀ t := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hCREdge
    exact hcontact₀ p hpT t htT (by simpa only [hrp, hrt'] using hpt)
      ⟨x, by simpa only [hrp, hMp] using hx,
        y, by simpa only [hrt', hMt] using hy, hxy⟩
  obtain ⟨e, hep, hez, het⟩ := trade_normalize (b₀ p) (b₀ z) (b₀ t) hpzb hptb
  let b : V → Fin 6 := fun x => e (b₀ x)
  have hb : ∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, G.graph.Adj x y → b x ≠ b y :=
    fun x hx y hy adj h => hb₀ x hx y hy adj (e.injective h)
  have heq : ∀ x ∈ T, ∀ y ∈ T, r x = r y → b x = b y :=
    fun x hx y hy h => congrArg e (heq₀ x hx y hy h)
  have hcontact : ∀ x ∈ T, ∀ y ∈ T, r x ≠ r y →
      (∃ a ∈ M (r x), ∃ c ∈ M (r y), G.graph.Adj a c) → b x ≠ b y :=
    fun x hx y hy hn had h => hcontact₀ x hx y hy hn had (e.injective h)
  have hbp : b p = 1 := hep
  have hbq : b q = 1 := (heq q hqT p hpT (hrq.trans hrp.symm)).trans hbp
  have hbz : b z = 2 := hez
  have hbt : b t = 2 ∨ b t = 3 := het
  have hok : Set.InjOn b (↑U : Set V) ∧ Disjoint (U.image b) (P.image b) := by
    by_contra hbad
    have hpal : ∀ a ∈ P.image b, a = 1 ∨ a = 2 ∨ a = b t := by
      intro a ha
      obtain ⟨x, hx, e⟩ := mem_image.mp ha
      rw [← e]
      rcases hPcases x hx with h | h | h | h
      · rw [h]; exact Or.inl hbp
      · rw [h]; exact Or.inl hbq
      · rw [h]; exact Or.inr (Or.inl hbz)
      · rw [h]; exact Or.inr (Or.inr rfl)
    obtain ⟨k, hkfix, hkinj, hk⟩ := trade_relabel U P b (b t) hbt hU hpal hbad
    have hfixP : ∀ x ∈ P, k (b x) = b x :=
      fun x hx => hkfix _ (mem_image_of_mem b hx)
    have hbIm : ∀ x ∈ T, b x ∈ (U ∪ P).image b := by
      intro x hx
      exact mem_image_of_mem b (hTP ▸ hx)
    let l (x : V) := if m x ∈ U then k (b (m x)) else 0
    have hl : ∀ x ∈ N, l x = 0 ∨ l x = 5 ∨ l x = 1 ∨ l x = 2 ∨ l x = b t := by
      intro x hx
      by_cases hu : m x ∈ U
      · simpa only [l, if_pos hu] using hk (m x) (mem_union.mpr (Or.inl hu))
      · exact Or.inl (by simp only [l, if_neg hu])
    have hlconst : ∀ x ∈ N, ∀ y ∈ N, G.graph.Adj x y → l x = l y := by
      intro x hx y hy adj
      have w : Within G.graph (fun v => v ∈ N) x y := (Within.refl hx).step adj hy
      simp only [l, hmconst x y w]
    have hlmiss : ∀ j ∈ P, ∀ x ∈ N, ∀ y ∈ M (r j), G.graph.Adj x y → l x ≠ b j := by
      intro j hj x hx y hy adj
      by_cases hu : m x ∈ U
      · have hmx := (hmN x hx).1
        have hrm : r (m x) = m x := (hrN _ hmx).trans (hmN x hx).2
        have hxM : x ∈ M (r (m x)) :=
          (hmemM _ _).mpr ⟨hND hx, (hrN x hx).trans hrm.symm⟩
        have hjN : r j ∉ N := by
          rcases hrP j hj with h | h | h
          · rw [h]; exact hpN
          · rw [h]; exact htN
          · rw [h]; exact hzN
        have hdiff : r (m x) ≠ r j := fun h => hjN ((hrm.symm.trans h) ▸ hmx)
        have hc := hcontact (m x) (hUT hu) j (hPT hj) hdiff ⟨x, hxM, y, hy, adj⟩
        intro h
        apply hc
        apply hkinj (hbIm _ (hUT hu)) (hbIm _ (hPT hj))
        simpa only [l, if_pos hu, hfixP j hj] using h
      · simp only [l, if_neg hu]
        rcases hpal (b j) (mem_image_of_mem b hj) with h | h | h
        · rw [h]; decide
        · rw [h]; decide
        · rcases hbt with e | e <;> rw [h, e] <;> decide
    have hlC : ∀ x ∈ N, ∀ y ∈ C, G.graph.Adj x y → l x ≠ 1 := by
      intro x hx y hy adj
      rw [← hbp]
      exact hlmiss p (by simp [P]) x hx y (by simpa only [hrp, hMp] using hy) adj
    have hlR : ∀ x ∈ N, ∀ y ∈ R, G.graph.Adj x y → l x ≠ b t := by
      intro x hx y hy adj
      exact hlmiss t (by simp [P]) x hx y (by simpa only [hrt', hMt] using hy) adj
    have hlz : ∀ x ∈ N, G.graph.Adj x z → l x ≠ 2 := by
      intro x hx adj
      rw [← hbz]
      exact hlmiss z (by simp [P]) x hx z hzM adj
    obtain ⟨d, hd, hdU, hdC, hdz, hdt⟩ :=
      trade_repaint G D C R z t f g (b t) l hf hg hfg hgC hgR hgz hfz hgt hft hrt
        hbt hl hlconst hlC hlR hlz
    have hmatch : ∀ x ∈ T, d x = k (b x) := by
      intro x hx
      rcases hTcases x hx with hu | h | h | h | h
      · have hmU' := hmU x hu
        have hn := hUN hu
        have hrm : r (m x) = r x :=
          (hrN _ (hmN x hn).1).trans ((hmN x hn).2.trans (hrN x hn).symm)
        rw [hdU x hn (hgU x hu)]
        simp only [l, if_pos hmU', heq (m x) (hUT hmU') x hx hrm]
      · subst x
        rw [hfixP p (by simp [P]), hbp]
        exact hdC p (hCD hcp) hcp hgp
      · subst x
        rw [hfixP q (by simp [P]), hbq]
        exact hdC q (hCD hcq) hcq hgq
      · subst x
        rw [hfixP z (by simp [P]), hbz]
        exact hdz
      · subst x
        rw [hfixP t (by simp [P])]
        exact hdt
    have hleft : ∀ x ∉ B, x ∈ D := by
      intro x hx
      by_cases ha : x ∈ A
      · exact mem_union.mpr (Or.inl ha)
      · exact hTD ((hTiff x).mpr ⟨ha, hx⟩)
    have hright : ∀ x ∉ A, x ∈ B ∪ T := by
      intro x hx
      by_cases ha : x ∈ B
      · exact mem_union.mpr (Or.inl ha)
      · exact mem_union.mpr (Or.inr ((hTiff x).mpr ⟨hx, ha⟩))
    have hcol := Glue.partition_glue G 6 A B d b hsep
      (fun x hx y hy => hd x (hleft x hx) y (hleft y hy))
      (fun x hx y hy => hb x (hright x hx) y (hright y hy))
      (by
        intro x hxA hxB y hyA hyB
        have hx := (hTiff x).mpr ⟨hxA, hxB⟩
        have hy := (hTiff y).mpr ⟨hyA, hyB⟩
        rw [hmatch x hx, hmatch y hy]
        exact ⟨fun h => hkinj (hbIm x hx) (hbIm y hy) h, congrArg k⟩)
    first
    | exact hcrit.1 hcol
    | exact hcrit.not_colorable hcol
    | unfold SevenColour.CriticalAt at hcrit
      aesop
  refine ⟨?_, b, hb, hbp, hbq, hbz, hbt, hok.1, hok.2⟩
  intro u hu v hv hne w
  apply hne
  apply hok.1 hu hv
  apply heq u (hUT hu) v (hUT hv)
  rw [hrN u (hUN hu), hrN v (hUN hv)]
  exact hmconst u v w

end PaperFour.OneEdgeTradeContactQuotientProfiles

#print axioms PaperFour.OneEdgeTradeContactQuotientProfiles.one_edge_trade_contact_quotient_profiles
