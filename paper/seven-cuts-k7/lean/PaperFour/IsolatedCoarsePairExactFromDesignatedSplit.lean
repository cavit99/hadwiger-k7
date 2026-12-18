import PaperFour.SwitchOne
import PaperFour.TripleDominate

namespace PaperFour.IsolatedCoarsePairExactFromDesignatedSplit
open C21 C21.Graph Finset
open scoped Classical
private theorem normalizeThree (a b c : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : Fin 6 ≃ Fin 6, e a = 0 ∧ e b = 1 ∧ e c = 2 := by
  let e₀ : Fin 6 ≃ Fin 6 := Equiv.swap a 0
  have ha : e₀ a = 0 := by simp [e₀]
  have hb : e₀ b ≠ 0 := by
    rw [← ha]
    exact fun h => hab (e₀.injective h).symm
  let e₁ : Fin 6 ≃ Fin 6 := Equiv.swap (e₀ b) 1
  have ha' : e₁ (e₀ a) = 0 := by
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne hb.symm (by decide)
  have hb' : e₁ (e₀ b) = 1 := by simp [e₁]
  let d := e₁ (e₀ c)
  have hd₀ : d ≠ 0 := by
    rw [← ha']
    exact fun h => hac (e₀.injective (e₁.injective h)).symm
  have hd₁ : d ≠ 1 := by
    rw [← hb']
    exact fun h => hbc (e₀.injective (e₁.injective h)).symm
  let e₂ : Fin 6 ≃ Fin 6 := Equiv.swap d 2
  refine ⟨(e₀.trans e₁).trans e₂, ?_, ?_, ?_⟩
  · change e₂ (e₁ (e₀ a)) = 0
    rw [ha']
    exact Equiv.swap_apply_of_ne_of_ne hd₀.symm (by decide)
  · change e₂ (e₁ (e₀ b)) = 1
    rw [hb']
    exact Equiv.swap_apply_of_ne_of_ne hd₁.symm (by decide)
  · change e₂ d = 2
    simp [e₂]

private theorem switchTo (G : Graph) (D : Finset (Fin G.n))
    (f : Fin G.n → Fin 6) (z : Fin G.n) (i : Fin 6)
    (hz : z ∈ D) (hzi : f z ≠ i)
    (hf : ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → f a ≠ f b) :
    ∃ g : Fin G.n → Fin 6,
      (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b) ∧
      g z = i ∧
      ∀ w ∈ D,
        ¬ Within G.graph (fun x => x ∈ D ∧ (f x = f z ∨ f x = i)) z w →
        g w = f w := by
  classical
  by_cases hi : ∃ v ∈ D, f v = i
  · obtain ⟨v, hv, hvi⟩ := hi
    have hzv : f z ≠ f v := by simpa only [hvi] using hzi
    obtain ⟨g, hg, hs, hk⟩ := PaperFour.SwitchOne.switch_one G D f z v hz hv hzv hf
    refine ⟨g, hg, ?_, ?_⟩
    · calc
        g z = Equiv.swap (f z) (f v) (f z) := hs z hz (.refl ⟨hz, Or.inl rfl⟩)
        _ = f v := by simp
        _ = i := hvi
    · intro w hw h
      exact hk w hw (by simpa only [hvi] using h)
  · let g : Fin G.n → Fin 6 := fun w => if w = z then i else f w
    refine ⟨g, ?_, by simp [g], ?_⟩
    · intro a ha b hb e
      by_cases haz : a = z <;> by_cases hbz : b = z
      · exact (hf a ha b hb e (by rw [haz, hbz])).elim
      · simpa [g, haz, hbz] using
          (fun h : i = f b => hi ⟨b, hb, h.symm⟩)
      · simpa [g, haz, hbz] using
          (fun h : f a = i => hi ⟨a, ha, h⟩)
      · simpa [g, haz, hbz] using hf a ha b hb e
    · intro w hw h
      have hwz : w ≠ z := by
        intro he
        apply h
        rw [he]
        exact .refl ⟨hz, Or.inl rfl⟩
      simp [g, hwz]

theorem isolated_coarse_pair_exact_from_designated_split : ∀ (G : Graph) (D T U : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let W := ({p,q,z,t} : Finset (Fin G.n)); let P := ({p,q} : Finset (Fin G.n)); let S := ({3,4,5} : Finset (Fin 6)); let proper := fun (g : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b; let stable := fun (I : Finset (Fin G.n)) => G.graph.IsIndepSet (↑I : Set (Fin G.n)); [p,q,z,t].Nodup → T ⊆ D → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, stable I → I.card ≤ 3) → (∀ I ⊆ W, I.card = 3 → ¬ stable I) → proper f → (∀ u ∈ U, ∀ v ∈ U, f u = f v) → f p = f q → (∀ g : Fin G.n → Fin 6, proper g → (∀ u ∈ U, g u = 0) → g p = 1 → g q = 1 → g z = 2 → g t = 2 → (G.graph.Adj p z ∨ G.graph.Adj q z) → (G.graph.Adj p t ∨ G.graph.Adj q t) → ∃ i ∈ S, ¬ Within G.graph (fun w => w ∈ D ∧ (g w = 2 ∨ g w = i)) z t) → ∃ g : Fin G.n → Fin 6, proper g ∧ ∀ a ∈ T, ∀ b ∈ T, g a = g b ↔ a = b ∨ (a ∈ U ∧ b ∈ U) ∨ (a ∈ P ∧ b ∈ P) := by
  classical
  intro G D T U p q z t f W P S proper stable
  intro hn hTD hT hdis hU hbound hno hf hfU hfP hsplit
  have hp : p ∉ [q,z,t] := (List.nodup_cons.mp hn).1
  have hq : q ∉ [z,t] := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
  have hpq : p ≠ q := fun h => hp (by simp [h])
  have hpz : p ≠ z := fun h => hp (by simp [h])
  have hpt : p ≠ t := fun h => hp (by simp [h])
  have hqz : q ≠ z := fun h => hq (by simp [h])
  have hqt : q ≠ t := fun h => hq (by simp [h])
  have hpW : p ∈ W := by simp [W]
  have hqW : q ∈ W := by simp [W]
  have hzW : z ∈ W := by simp [W]
  have htW : t ∈ W := by simp [W]
  have hUT : U ⊆ T := by rw [hT]; exact Finset.subset_union_left
  have hWT : W ⊆ T := by rw [hT]; exact Finset.subset_union_right
  have hpD := hTD (hWT hpW)
  have hqD := hTD (hWT hqW)
  have hzD := hTD (hWT hzW)
  have htD := hTD (hWT htW)
  have hnpq : ¬ G.graph.Adj p q := fun e => hf p hpD q hqD e hfP
  have sees (w : Fin G.n) (hw : w ∈ W) (hwp : w ≠ p) (hwq : w ≠ q) :
      G.graph.Adj p w ∨ G.graph.Adj q w := by
    apply Classical.byContradiction
    intro h
    have ep : ¬ G.graph.Adj p w := fun e => h (Or.inl e)
    have eq : ¬ G.graph.Adj q w := fun e => h (Or.inr e)
    have hsub : ({w,p,q} : Finset (Fin G.n)) ⊆ W := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hw
      · exact hpW
      · exact hqW
    have hcard : ({w,p,q} : Finset (Fin G.n)).card = 3 := by
      have hw' : w ∉ ({p,q} : Finset (Fin G.n)) := by simp [hwp, hwq]
      have hp' : p ∉ ({q} : Finset (Fin G.n)) := by simp [hpq]
      rw [Finset.card_insert_of_notMem hw', Finset.card_insert_of_notMem hp']
      simp
    apply hno _ hsub hcard
    intro a ha b hb hab e
    change a ∈ ({w,p,q} : Finset (Fin G.n)) at ha
    change b ∈ ({w,p,q} : Finset (Fin G.n)) at hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
      | exact hab rfl
      | exact ep e
      | exact ep e.symm
      | exact eq e
      | exact eq e.symm
      | exact hnpq e
      | exact hnpq e.symm
  have hseez := sees z hzW hpz.symm hqz.symm
  have hseet := sees t htW hpt.symm hqt.symm
  have avoidP (g : Fin G.n → Fin 6) (hg : proper g) (hgP : g p = g q)
      (w : Fin G.n) (hw : w ∈ D) (he : G.graph.Adj p w ∨ G.graph.Adj q w) :
      g w ≠ g p := by
    rcases he with e | e
    · exact (hg p hpD w hw e).symm
    · rw [hgP]
      exact (hg q hqD w hw e).symm
  have avoidU (g : Fin G.n → Fin 6) (hg : proper g)
      (hgU : ∀ u ∈ U, ∀ v ∈ U, g u = g v)
      (u : Fin G.n) (hu : u ∈ U) (w : Fin G.n) (hw : w ∈ W) : g u ≠ g w := by
    intro h
    have hwU : w ∉ U := fun hm => (Finset.disjoint_left.mp hdis) hm hw
    have hsub : insert w U ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hWT hw
      · exact hUT hx
    have hmono (x : Fin G.n) (hx : x ∈ insert w U) : g x = g u := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h.symm
      · exact hgU x hx u hu
    have hs : stable (insert w U) := by
      intro a ha b hb hab e
      exact hg a (hTD (hsub ha)) b (hTD (hsub hb)) e
        ((hmono a ha).trans (hmono b hb).symm)
    have hle := hbound (insert w U) hsub hs
    rw [Finset.card_insert_of_notMem hwU, hU] at hle
    omega
  have exactColors (g : Fin G.n → Fin 6) (hg : proper g)
      (hgU : ∀ u ∈ U, ∀ v ∈ U, g u = g v) (hgP : g p = g q) (hzt : g z ≠ g t) :
      ∀ a ∈ T, ∀ b ∈ T, g a = g b ↔
        a = b ∨ (a ∈ U ∧ b ∈ U) ∨ (a ∈ P ∧ b ∈ P) := by
    have onP (x : Fin G.n) (hx : x ∈ P) : g x = g p := by
      change x ∈ ({p,q} : Finset (Fin G.n)) at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rfl
      · exact hgP.symm
    have casesW (x : Fin G.n) (hx : x ∈ W) : x ∈ P ∨ x = z ∨ x = t := by
      simpa only [W, P, Finset.mem_insert, Finset.mem_singleton, or_assoc] using hx
    have hzp := avoidP g hg hgP z hzD hseez
    have htp := avoidP g hg hgP t htD hseet
    intro a ha b hb
    constructor
    · intro hab
      rw [hT, Finset.mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Or.inr (Or.inl ⟨ha, hb⟩)
      · exact (avoidU g hg hgU a ha b hb hab).elim
      · exact (avoidU g hg hgU b hb a ha hab.symm).elim
      · rcases casesW a ha with haP | haz | hat <;>
          rcases casesW b hb with hbP | hbz | hbt
        · exact Or.inr (Or.inr ⟨haP, hbP⟩)
        · rw [onP a haP, hbz] at hab
          exact (hzp hab.symm).elim
        · rw [onP a haP, hbt] at hab
          exact (htp hab.symm).elim
        · rw [haz, onP b hbP] at hab
          exact (hzp hab).elim
        · exact Or.inl (haz.trans hbz.symm)
        · rw [haz, hbt] at hab
          exact (hzt hab).elim
        · rw [hat, onP b hbP] at hab
          exact (htp hab).elim
        · rw [hat, hbz] at hab
          exact (hzt hab.symm).elim
        · exact Or.inl (hat.trans hbt.symm)
    · rintro (h | ⟨haU, hbU⟩ | ⟨haP, hbP⟩)
      · exact congrArg g h
      · exact hgU a haU b hbU
      · exact (onP a haP).trans (onP b hbP).symm
  by_cases hzt : f z = f t
  · have hUn : U.Nonempty := Finset.card_pos.mp (by rw [hU]; decide)
    obtain ⟨u₀, hu₀⟩ := hUn
    obtain ⟨e, e₀, e₁, e₂⟩ := normalizeThree (f u₀) (f p) (f z)
      (avoidU f hf hfU u₀ hu₀ p hpW) (avoidU f hf hfU u₀ hu₀ z hzW)
      (avoidP f hf hfP z hzD hseez).symm
    let g : Fin G.n → Fin 6 := fun x => e (f x)
    have hg : proper g := by
      intro a ha b hb adj he
      exact hf a ha b hb adj (e.injective he)
    have hgU : ∀ u ∈ U, g u = 0 := by
      intro u hu
      change e (f u) = 0
      rw [hfU u hu u₀ hu₀, e₀]
    have hgp : g p = 1 := e₁
    have hgq : g q = 1 := by
      change e (f q) = 1
      rw [← hfP, e₁]
    have hgz : g z = 2 := e₂
    have hgt : g t = 2 := by
      change e (f t) = 2
      rw [← hzt, e₂]
    obtain ⟨i, hi, hpath⟩ := hsplit g hg hgU hgp hgq hgz hgt hseez hseet
    have hic : i = 3 ∨ i = 4 ∨ i = 5 := by simpa [S] using hi
    have hi0 : (0 : Fin 6) ≠ i := by rcases hic with rfl | rfl | rfl <;> decide
    have hi1 : (1 : Fin 6) ≠ i := by rcases hic with rfl | rfl | rfl <;> decide
    have hi2 : (2 : Fin 6) ≠ i := by rcases hic with rfl | rfl | rfl <;> decide
    obtain ⟨g', hg', hgz', hkeep⟩ := switchTo G D g z i hzD (by rwa [hgz]) hg
    have keep (w : Fin G.n) (hw : w ∈ D) (hc : g w = 0 ∨ g w = 1) :
        g' w = g w := by
      apply hkeep w hw
      intro path
      have hh := path.finish.2
      rw [hgz] at hh
      rcases hc with hc | hc
      · rw [hc] at hh
        exact hh.elim (by decide) hi0
      · rw [hc] at hh
        exact hh.elim (by decide) hi1
    have hgU' (u : Fin G.n) (hu : u ∈ U) : g' u = 0 :=
      (keep u (hTD (hUT hu)) (Or.inl (hgU u hu))).trans (hgU u hu)
    have hgp' := (keep p hpD (Or.inr hgp)).trans hgp
    have hgq' := (keep q hqD (Or.inr hgq)).trans hgq
    have hgt' : g' t = 2 :=
      (hkeep t htD (by simpa only [hgz] using hpath)).trans hgt
    refine ⟨g', hg', exactColors g' hg' ?_ (hgp'.trans hgq'.symm) ?_⟩
    · intro u hu v hv
      exact (hgU' u hu).trans (hgU' v hv).symm
    · rw [hgz', hgt']
      exact hi2.symm
  · exact ⟨f, hf, exactColors f hf hfU hfP hzt⟩

end PaperFour.IsolatedCoarsePairExactFromDesignatedSplit

#print axioms PaperFour.IsolatedCoarsePairExactFromDesignatedSplit.isolated_coarse_pair_exact_from_designated_split
