import PaperFour.Glue
import PaperFour.TripleDominate
import PaperFour.IntervalSwap

namespace PaperFour.OrderingSafeOwnedSplitGlue
open C21 C21.Graph Finset
open scoped Classical
private theorem owned_split_rename {V : Type*} [DecidableEq V]
    (U W : Finset V) (g : V → Fin 6)
    (h0 : (0 : Fin 6) ∉ W.image g) (h5 : (5 : Fin 6) ∉ W.image g)
    (hc : (U.image g \ W.image g).card ≤ 2) :
    ∃ r : Fin 6 → Fin 6,
      (∀ i ∈ W.image g, r i = i) ∧
      (∀ i ∉ W.image g, r i = 0 ∨ r i = 5) ∧
      (∀ x ∈ U ∪ W, ∀ y ∈ U ∪ W, r (g x) = r (g y) ↔ g x = g y) := by
  classical
  let F := U.image g \ W.image g
  obtain ⟨s, hs⟩ : ∃ s : Fin 6, F.Nonempty → s ∈ F := by
    by_cases h : F.Nonempty
    · obtain ⟨s, hs⟩ := h
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun hn => (h hn).elim⟩
  have hrest (a b : Fin 6) (ha : a ∈ F) (hb : b ∈ F)
      (has : a ≠ s) (hbs : b ≠ s) : a = b := by
    by_contra hab
    have hsub : ({a, b, s} : Finset (Fin 6)) ⊆ F := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h
      · exact h.symm ▸ ha
      · exact h.symm ▸ hb
      · exact h.symm ▸ hs ⟨a, ha⟩
    have han : a ∉ ({b, s} : Finset (Fin 6)) := by simp [hab, has]
    have hbn : b ∉ ({s} : Finset (Fin 6)) := by simp [hbs]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem han, Finset.card_insert_of_notMem hbn,
      Finset.card_singleton] at hle
    exact (by decide : ¬ (3 : ℕ) ≤ 2) (hle.trans hc)
  let r (i : Fin 6) := if i ∈ W.image g then i else if i = s then 0 else 5
  have hrW (i) (hi : i ∈ W.image g) : r i = i := ite_eq_left hi
  have hrF (i) (hi : i ∉ W.image g) : r i = 0 ∨ r i = 5 := by
    by_cases h : i = s
    · exact Or.inl (by simp only [r, ite_eq_right hi, ite_eq_left h])
    · exact Or.inr (by simp only [r, ite_eq_right hi, ite_eq_right h])
  have hmix (i j) (hi : i ∈ W.image g) (hj : j ∉ W.image g) : r i ≠ r j := by
    intro he
    rw [hrW i hi] at he
    rcases hrF j hj with h | h
    · exact h0 ((he.trans h) ▸ hi)
    · exact h5 ((he.trans h) ▸ hi)
  have hmem (x) (hx : x ∈ U ∪ W) (hn : g x ∉ W.image g) : g x ∈ F := by
    apply Finset.mem_sdiff.mpr
    refine ⟨?_, hn⟩
    rcases Finset.mem_union.mp hx with hu | hw
    · exact Finset.mem_image.mpr ⟨x, hu, rfl⟩
    · exact (hn (Finset.mem_image.mpr ⟨x, hw, rfl⟩)).elim
  refine ⟨r, hrW, hrF, ?_⟩
  intro x hx y hy
  refine ⟨?_, fun h => congrArg r h⟩
  intro he
  by_cases hxa : g x ∈ W.image g
  · by_cases hya : g y ∈ W.image g
    · simpa only [hrW _ hxa, hrW _ hya] using he
    · exact (hmix _ _ hxa hya he).elim
  · by_cases hya : g y ∈ W.image g
    · exact (hmix _ _ hya hxa he.symm).elim
    · by_cases hxs : g x = s
      · by_cases hys : g y = s
        · exact hxs.trans hys.symm
        · have hbad : (0 : Fin 6) = 5 := by
            simpa only [r, ite_eq_right hxa, ite_eq_right hya, ite_eq_left hxs,
              ite_eq_right hys] using he
          exact ((by decide : (0 : Fin 6) ≠ 5) hbad).elim
      · by_cases hys : g y = s
        · have hbad : (5 : Fin 6) = 0 := by
            simpa only [r, ite_eq_right hxa, ite_eq_right hya, ite_eq_right hxs,
              ite_eq_left hys] using he
          exact ((by decide : (5 : Fin 6) ≠ 0) hbad).elim
        · exact hrest _ _ (hmem x hx hxa) (hmem y hy hya) hxs hys
theorem ordering_safe_owned_split_glue : ∀ (G : Graph) (T A B U R L : Finset (Fin G.n)) (p q z t : Fin G.n) (f g : Fin G.n → Fin 6), let D := A ∪ T; let W := ({p,q,z,t} : Finset (Fin G.n)); let N := D \ (R ∪ L); let C := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w); let proper := fun (E : Finset (Fin G.n)) (d : Fin G.n → Fin 6) => ∀ a ∈ E ∪ T, ∀ b ∈ E ∪ T, G.graph.Adj a b → d a ≠ d b; G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → [p,q,z,t].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → R ⊆ D → L ⊆ D \ R → R ∩ T = {p,q} → L ∩ T = {z,t} → proper A f → proper B g → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 3 → (∀ w ∈ R, f w = 1 ∨ f w = 4) → (∀ w ∈ L, f w = 2 ∨ f w = 3) → g p = 1 → g q = 1 → g z = 2 → (g t = 3 ∨ (g t = 1 ∧ ∃ e, proper A e ∧ e p = 1 ∧ e q = 1 ∧ e t = 1 ∧ (∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w)))) → (∀ u ∈ U, ∀ v ∈ U, C u = C v → g u = g v) → (U.image g \ W.image g).card ≤ 2 → (∀ u ∈ U, g u = 1 → ∀ a ∈ C u, ∀ b ∈ R, ¬ G.graph.Adj a b) → (∀ u ∈ U, g u = 2 → ∀ a ∈ C u, ∀ b ∈ L, f b = 2 → ¬ G.graph.Adj a b) → (∀ u ∈ U, g t = 3 → g u = 3 → ∀ a ∈ C u, ∀ b ∈ L, f b = 3 → ¬ G.graph.Adj a b) → G.graph.Colorable 6 := by
  classical
  intro G T A B U R L p q z t f g D W N C proper
  intro hsep hcover hnd hT hdis hUcard halpha hR hL hRT hLT hf hg hfU
    hfp hfq hfz hft hfR hfL hgp hgq hgz hgt hcoh hfresh hex1 hex2 hex3
  have hUT : U ⊆ T := by
    intro x hx
    rw [hT]
    exact Finset.mem_union.mpr (Or.inl hx)
  have hWT : W ⊆ T := by
    intro x hx
    rw [hT]
    exact Finset.mem_union.mpr (Or.inr hx)
  have hTD : T ⊆ D := fun _ hx => Finset.mem_union.mpr (Or.inr hx)
  have hRLD : R ∪ L ⊆ D := by
    intro x hx
    rcases Finset.mem_union.mp hx with hr | hl
    · exact hR hr
    · exact (Finset.mem_sdiff.mp (hL hl)).1
  have hWRL : W ⊆ R ∪ L := by
    have hpq : ({p,q} : Finset (Fin G.n)) ⊆ R := by
      rw [← hRT]
      exact fun _ hx => (Finset.mem_inter.mp hx).1
    have hzt : ({z,t} : Finset (Fin G.n)) ⊆ L := by
      rw [← hLT]
      exact fun _ hx => (Finset.mem_inter.mp hx).1
    intro x hx
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h <;> rw [h]
    · exact Finset.mem_union.mpr (Or.inl (hpq (by simp)))
    · exact Finset.mem_union.mpr (Or.inl (hpq (by simp)))
    · exact Finset.mem_union.mpr (Or.inr (hzt (by simp)))
    · exact Finset.mem_union.mpr (Or.inr (hzt (by simp)))
  have hUN : U ⊆ N := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨hTD (hUT hx), ?_⟩
    intro h
    apply Finset.disjoint_left.mp hdis hx
    rcases Finset.mem_union.mp h with hr | hl
    · have hm : x ∈ R ∩ T := Finset.mem_inter.mpr ⟨hr, hUT hx⟩
      rw [hRT] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with he | he <;> simp [W, he]
    · have hm : x ∈ L ∩ T := Finset.mem_inter.mpr ⟨hl, hUT hx⟩
      rw [hLT] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with he | he <;> simp [W, he]
  have hW (i : Fin 6) : i ∈ W.image g ↔ i = 1 ∨ i = 2 ∨ i = g t := by
    simp only [W, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
      Finset.mem_singleton, hgp, hgq, hgz, ← or_assoc, or_self]
  have hW0 : (0 : Fin 6) ∉ W.image g := by
    rcases hgt with ht | ⟨ht, _⟩ <;> rw [hW, ht] <;> decide
  have hW5 : (5 : Fin 6) ∉ W.image g := by
    rcases hgt with ht | ⟨ht, _⟩ <;> rw [hW, ht] <;> decide
  obtain ⟨r, hrW, hrF, hrMatch⟩ := owned_split_rename U W g hW0 hW5 hfresh
  have hno1 (ht : g t = 1) (u) (hu : u ∈ U) : g u ≠ 1 := by
    intro hgu
    have hp := (List.nodup_cons.mp hnd).1
    have hq := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hpq : p ≠ q := fun h => hp (by simp [h])
    have hpt : p ≠ t := fun h => hp (by simp [h])
    have hqt : q ≠ t := fun h => hq (by simp [h])
    let I := insert u ({p,q,t} : Finset (Fin G.n))
    have huI : u ∉ ({p,q,t} : Finset (Fin G.n)) := by
      intro hm
      apply Finset.disjoint_left.mp hdis hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with he | he | he <;> simp [W, he]
    have hI (x) (hx : x ∈ I) : x ∈ T ∧ g x = 1 := by
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with he | he | he | he <;> rw [he]
      · exact ⟨hUT hu, hgu⟩
      · exact ⟨hWT (by simp [W]), hgp⟩
      · exact ⟨hWT (by simp [W]), hgq⟩
      · exact ⟨hWT (by simp [W]), ht⟩
    have hind : G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
      intro x hx y hy hne hadj
      have hx' := hI x (show x ∈ I from hx)
      have hy' := hI y (show y ∈ I from hy)
      exact hg x (Finset.mem_union.mpr (Or.inr hx'.1))
        y (Finset.mem_union.mpr (Or.inr hy'.1)) hadj (hx'.2.trans hy'.2.symm)
    have hpI : p ∉ ({q,t} : Finset (Fin G.n)) := by simp [hpq, hpt]
    have hqI : q ∉ ({t} : Finset (Fin G.n)) := by simp [hqt]
    have hcard : I.card = 4 := by
      change (insert u ({p,q,t} : Finset (Fin G.n))).card = 4
      rw [Finset.card_insert_of_notMem huI, Finset.card_insert_of_notMem hpI,
        Finset.card_insert_of_notMem hqI, Finset.card_singleton]
    have hle := halpha I (fun x hx => (hI x hx).1) hind
    rw [hcard] at hle
    exact (by decide : ¬ (4 : ℕ) ≤ 3) hle
  obtain ⟨b, hb, hbp, hbq, hbz, hbt, hbf⟩ :
      ∃ b : Fin G.n → Fin 6, proper A b ∧ b p = 1 ∧ b q = 1 ∧ b z = 2 ∧
        b t = g t ∧ (∀ v ∈ D, b v = f v ∨
          (g t = 1 ∧ b v = Equiv.swap (1 : Fin 6) 3 (f v))) := by
    rcases hgt with ht | ⟨ht, e, he, hep, heq, het, hed⟩
    · exact ⟨f, hf, hfp, hfq, hfz, hft.trans ht.symm, fun _ _ => Or.inl rfl⟩
    · have hzD : z ∈ D := hTD (hWT (by simp [W]))
      have hez : e z = 2 := by
        rcases hed z hzD with h | h
        · exact h.trans hfz
        · rw [hfz] at h
          exact h.trans (by decide)
      refine ⟨e, he, hep, heq, hez, het.trans ht.symm, ?_⟩
      intro v hv
      exact (hed v hv).imp id (fun h => ⟨ht, h⟩)
  have hb_same (ht : g t = 3) (v) (hv : v ∈ D) : b v = f v :=
    (hbf v hv).resolve_right (fun h =>
      (by decide : (3 : Fin 6) ≠ 1) (ht.symm.trans h.1))
  have hbU (u) (hu : u ∈ U) : b u = 0 := by
    rcases hbf u (hTD (hUT hu)) with h | ⟨_, h⟩
    · exact h.trans (hfU u hu)
    · rw [h, hfU u hu]
      decide
  have hfRL (v) (hv : v ∈ R ∪ L) : f v = 1 ∨ f v = 2 ∨ f v = 3 ∨ f v = 4 := by
    rcases Finset.mem_union.mp hv with hr | hl
    · rcases hfR v hr with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases hfL v hl with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  have hbRL (v) (hv : v ∈ R ∪ L) : b v ≠ 0 ∧ b v ≠ 5 := by
    rcases hbf v (hRLD hv) with he | ⟨_, he⟩ <;> rw [he] <;>
      rcases hfRL v hv with h | h | h | h <;> rw [h] <;> decide
  have hbexit (u) (hu : u ∈ U) (a) (ha : a ∈ C u) (v) (hv : v ∈ R ∪ L)
      (hadj : G.graph.Adj a v) : b v ≠ r (g u) := by
    by_cases ho : g u ∈ W.image g
    · rw [hrW _ ho]
      rcases (hW _).mp ho with h1 | h2 | hgtu
      · have ht : g t = 3 := by
          rcases hgt with ht | ⟨ht, _⟩
          · exact ht
          · exact (hno1 ht u hu h1).elim
        rw [h1, hb_same ht v (hRLD hv)]
        rcases Finset.mem_union.mp hv with hr | hl
        · exact (hex1 u hu h1 a ha v hr hadj).elim
        · rcases hfL v hl with h | h <;> rw [h] <;> decide
      · rw [h2]
        intro he
        have hvf : f v = 2 := by
          rcases hbf v (hRLD hv) with h | ⟨_, h⟩
          · exact h.symm.trans he
          · apply (Equiv.swap (1 : Fin 6) 3).injective
            exact h.symm.trans (he.trans (by decide))
        rcases Finset.mem_union.mp hv with hr | hl
        · rcases hfR v hr with h | h
          · exact (by decide : (1 : Fin 6) ≠ 2) (h.symm.trans hvf)
          · exact (by decide : (4 : Fin 6) ≠ 2) (h.symm.trans hvf)
        · exact hex2 u hu h2 a ha v hl hvf hadj
      · rcases hgt with ht | ⟨ht, _⟩
        · have h3 := hgtu.trans ht
          rw [h3, hb_same ht v (hRLD hv)]
          intro he
          rcases Finset.mem_union.mp hv with hr | hl
          · rcases hfR v hr with h | h
            · exact (by decide : (1 : Fin 6) ≠ 3) (h.symm.trans he)
            · exact (by decide : (4 : Fin 6) ≠ 3) (h.symm.trans he)
          · exact hex3 u hu ht h3 a ha v hl he hadj
        · exact (hno1 ht u hu (hgtu.trans ht)).elim
    · rcases hrF _ ho with h | h
      · rw [h]
        exact (hbRL v hv).1
      · rw [h]
        exact (hbRL v hv).2
  have hmemC (u x : Fin G.n) :
      x ∈ C u ↔ x ∈ N ∧ Within G.graph (fun a => a ∈ N) u x :=
    Finset.mem_filter
  have hCeq {u v : Fin G.n} (h : Within G.graph (fun a => a ∈ N) u v) :
      C u = C v := by
    apply Finset.ext
    intro x
    simp only [hmemC]
    exact ⟨fun ⟨hx, hp⟩ => ⟨hx, h.reverse.trans hp⟩,
      fun ⟨hx, hp⟩ => ⟨hx, h.trans hp⟩⟩
  let k (S : Finset (Fin G.n)) : Fin 6 :=
    if h : ∃ u ∈ U, C u = S then r (g (Classical.choose h)) else 0
  have hk (u) (hu : u ∈ U) : k (C u) = r (g u) := by
    have h : ∃ v ∈ U, C v = C u := ⟨u, hu, rfl⟩
    have hv := Classical.choose_spec h
    change (if h' : ∃ v ∈ U, C v = C u then r (g (Classical.choose h')) else 0) = _
    rw [dif_pos h, hcoh _ hv.1 u hu hv.2]
  let d (x : Fin G.n) : Fin 6 :=
    if x ∈ N then Equiv.swap 0 (k (C x)) (b x) else b x
  have hd_in (x) (hx : x ∈ N) : d x = Equiv.swap 0 (k (C x)) (b x) := ite_eq_left hx
  have hd_out (x) (hx : x ∉ N) : d x = b x := ite_eq_right hx
  have hdexit (x) (hx : x ∈ N) (y) (hy : y ∈ R ∪ L)
      (hadj : G.graph.Adj x y) : d x ≠ b y := by
    have hbase := hb x (Finset.mem_sdiff.mp hx).1 y (hRLD hy) hadj
    rw [hd_in x hx]
    by_cases h : ∃ u ∈ U, C u = C x
    · obtain ⟨u, hu, he⟩ := h
      have hxc : x ∈ C u := by
        rw [he]
        exact (hmemC x x).mpr ⟨hx, Within.refl hx⟩
      have hkc : k (C x) = r (g u) := by rw [← he, hk u hu]
      have hfix : Equiv.swap 0 (k (C x)) (b y) = b y := by
        apply Equiv.swap_apply_of_ne_of_ne (hbRL y hy).1
        rw [hkc]
        exact hbexit u hu x hxc y hy hadj
      exact fun heq => hbase ((Equiv.swap 0 (k (C x))).injective (heq.trans hfix.symm))
    · have hk0 : k (C x) = 0 := dif_neg h
      rw [hk0, Equiv.swap_self]
      exact hbase
  have hdproper : proper A d := by
    intro x hx y hy hadj
    have hside (v) (hv : v ∈ D) (hn : v ∉ N) : v ∈ R ∪ L := by
      by_contra h
      exact hn (Finset.mem_sdiff.mpr ⟨hv, h⟩)
    by_cases hxn : x ∈ N <;> by_cases hyn : y ∈ N
    · have hw : Within G.graph (fun a => a ∈ N) x y :=
        Within.step (Within.refl hxn) hadj hyn
      rw [hd_in x hxn, hd_in y hyn, hCeq hw]
      exact fun h => hb x hx y hy hadj ((Equiv.swap 0 (k (C y))).injective h)
    · rw [hd_out y hyn]
      exact hdexit x hxn y (hside y hy hyn) hadj
    · rw [hd_out x hxn]
      exact (hdexit y hyn x (hside x hx hxn) hadj.symm).symm
    · rw [hd_out x hxn, hd_out y hyn]
      exact hb x hx y hy hadj
  have hdT (x) (hx : x ∈ T) : d x = r (g x) := by
    rw [hT] at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [hd_in x (hUN hx), hbU x hx, hk x hx, Equiv.swap_apply_left]
    · have hn : x ∉ N := fun h => (Finset.mem_sdiff.mp h).2 (hWRL hx)
      rw [hd_out x hn, hrW _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)]
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h | h <;> rw [h]
      · exact hbp.trans hgp.symm
      · exact hbq.trans hgq.symm
      · exact hbz.trans hgz.symm
      · exact hbt
  apply PaperFour.Glue.partition_glue G 6 A B d g hsep
  · have hside (x) (hx : x ∉ B) : x ∈ A ∪ T := by
      by_cases h : x ∈ A
      · exact Finset.mem_union.mpr (Or.inl h)
      · exact Finset.mem_union.mpr (Or.inr ((hcover x).mpr ⟨h, hx⟩))
    intro x hx y hy hadj
    exact hdproper x (hside x hx) y (hside y hy) hadj
  · have hside (x) (hx : x ∉ A) : x ∈ B ∪ T := by
      by_cases h : x ∈ B
      · exact Finset.mem_union.mpr (Or.inl h)
      · exact Finset.mem_union.mpr (Or.inr ((hcover x).mpr ⟨hx, h⟩))
    intro x hx y hy hadj
    exact hg x (hside x hx) y (hside y hy) hadj
  · intro x hxa hxb y hya hyb
    have hx := (hcover x).mpr ⟨hxa, hxb⟩
    have hy := (hcover y).mpr ⟨hya, hyb⟩
    rw [hdT x hx, hdT y hy]
    rw [hT] at hx hy
    exact hrMatch x hx y hy

end PaperFour.OrderingSafeOwnedSplitGlue

#print axioms PaperFour.OrderingSafeOwnedSplitGlue.ordering_safe_owned_split_glue
