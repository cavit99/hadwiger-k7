import PaperFour.OrderingOwnedSplitPrescription
import PaperFour.TransferReferencePaths
import PaperFour.IntervalSwap
import PaperFour.Glue
import PaperFour.WalkNodup

namespace PaperFour.TransferJointReferenceFromActualExtremeMinors
open C21 C21.Graph Finset
open scoped Classical
theorem reference_component_data (G : Graph) (A T R L : Finset (Fin G.n))
    (p q z t u v c : Fin G.n) :
    let H := A ∪ T
    let U : Finset (Fin G.n) := {u, v, c}
    let M := H \ (R ∪ L)
    let C := fun a => M.filter (fun w => Within G.graph (fun b => b ∈ M) a w)
    [p, q, z, t, u, v, c].Nodup →
      T = {p, q, z, t, u, v, c} →
      R ∩ T = {p, q} →
      L ∩ T = {z, t} →
      (U.image C).card = 3 →
      (∀ a ∈ U, a ∈ C a ∧ C a ∩ T = {a} ∧ C a ⊆ M ∧
        ∀ x ∈ C a, ∀ y ∈ H, y ∉ C a → G.graph.Adj x y → y ∈ R ∪ L) ∧
      (∀ a ∈ U, ∀ b ∈ U, a ≠ b → Disjoint (C a) (C b)) := by
  classical
  intro H U M C hnd hT hR hL hcard
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, not_false_eq_true, List.nodup_nil, and_true] at hnd
  rcases hnd with
    ⟨⟨hpq, hpz, hpt, hpu, hpv, hpc⟩, ⟨hqz, hqt, hqu, hqv, hqc⟩,
      ⟨hzt, hzu, hzv, hzc⟩, ⟨htu, htv, htc⟩, ⟨huv, huc⟩, hvc⟩
  have hmem (a x : Fin G.n) :
      x ∈ C a ↔ x ∈ M ∧ Within G.graph (fun b => b ∈ M) a x :=
    Finset.mem_filter
  have hUT : U ⊆ T := by
    intro a ha
    rw [hT]
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    exact Or.inr (Or.inr (Or.inr (Or.inr ha)))
  have hTM (a : Fin G.n) (ha : a ∈ T) : a ∈ M ↔ a ∈ U := by
    have hr : a ∈ R ↔ a ∈ ({p, q} : Finset (Fin G.n)) := by
      rw [← hR, Finset.mem_inter, and_iff_left ha]
    have hl : a ∈ L ↔ a ∈ ({z, t} : Finset (Fin G.n)) := by
      rw [← hL, Finset.mem_inter, and_iff_left ha]
    have hm : a ∈ M ↔ a ∉ R ∧ a ∉ L := by
      change (a ∈ (A ∪ T) \ (R ∪ L)) ↔ _
      simp only [Finset.mem_sdiff, Finset.mem_union, ha, or_true, true_and, not_or]
    rw [hm, hr, hl]
    simp only [U, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      rw [hT] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with hap | haq | haz | hat | haU
      · exact (h.1 (Or.inl hap)).elim
      · exact (h.1 (Or.inr haq)).elim
      · exact (h.2 (Or.inl haz)).elim
      · exact (h.2 (Or.inr hat)).elim
      · exact haU
    · rintro (hau | hav | hac)
      · subst a
        exact ⟨fun h => h.elim (Ne.symm hpu) (Ne.symm hqu),
          fun h => h.elim (Ne.symm hzu) (Ne.symm htu)⟩
      · subst a
        exact ⟨fun h => h.elim (Ne.symm hpv) (Ne.symm hqv),
          fun h => h.elim (Ne.symm hzv) (Ne.symm htv)⟩
      · subst a
        exact ⟨fun h => h.elim (Ne.symm hpc) (Ne.symm hqc),
          fun h => h.elim (Ne.symm hzc) (Ne.symm htc)⟩
  have hUcard : U.card = 3 := by
    have hu : u ∉ ({v, c} : Finset (Fin G.n)) := by simp [huv, huc]
    have hv : v ∉ ({c} : Finset (Fin G.n)) := by simp [hvc]
    change (insert u (insert v ({c} : Finset (Fin G.n)))).card = 3
    first
    | rw [Finset.card_insert_of_notMem hu, Finset.card_insert_of_notMem hv] <;> simp
    | rw [Finset.card_insert_of_not_mem hu, Finset.card_insert_of_not_mem hv] <;> simp
  have hinj (a b : Fin G.n) (ha : a ∈ U) (hb : b ∈ U)
      (heq : C a = C b) : a = b := by
    by_contra hab
    have himage : U.image C = (U.erase a).image C := by
      apply Finset.ext
      intro S
      simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨x, hx, hxS⟩
        by_cases hxa : x = a
        · subst x
          exact ⟨b, ⟨Ne.symm hab, hb⟩, heq.symm.trans hxS⟩
        · exact ⟨x, ⟨hxa, hx⟩, hxS⟩
      · rintro ⟨x, hx, hxS⟩
        exact ⟨x, hx.2, hxS⟩
    have hle : ((U.erase a).image C).card ≤ (U.erase a).card :=
      Finset.card_image_le
    rw [← himage, hcard, Finset.card_erase_of_mem ha, hUcard] at hle
    exact (by decide : ¬ (3 ≤ 3 - 1)) hle
  have hsame (a b x : Fin G.n) (ha : x ∈ C a) (hb : x ∈ C b) : C a = C b := by
    have hab := ((hmem a x).mp ha).2.trans ((hmem b x).mp hb).2.reverse
    apply Finset.ext
    intro y
    rw [hmem a y, hmem b y]
    exact ⟨fun hy => ⟨hy.1, hab.reverse.trans hy.2⟩,
      fun hy => ⟨hy.1, hab.trans hy.2⟩⟩
  have hself (a : Fin G.n) (ha : a ∈ U) : a ∈ C a := by
    have hm := (hTM a (hUT ha)).mpr ha
    exact (hmem a a).mpr ⟨hm, Within.refl hm⟩
  constructor
  · intro a ha
    refine ⟨hself a ha, ?_, ?_, ?_⟩
    · apply Finset.ext
      intro x
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hxC, hxT⟩
        have hxU := (hTM x hxT).mp ((hmem a x).mp hxC).1
        exact (hinj a x ha hxU (hsame a x x hxC (hself x hxU))).symm
      · intro hxa
        subst x
        exact ⟨hself a ha, hUT ha⟩
    · intro x hx
      exact ((hmem a x).mp hx).1
    · intro x hx y hy hyC e
      by_contra hyQ
      have hyM : y ∈ M := Finset.mem_sdiff.mpr ⟨hy, hyQ⟩
      exact hyC ((hmem a y).mpr ⟨hyM, Within.step ((hmem a x).mp hx).2 e hyM⟩)
  · intro a ha b hb hab
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact hab (hinj a b ha hb (hsame a b x hxA hxB))
theorem reference_repaint (G : Graph) (A T U R L : Finset (Fin G.n))
    (C : Fin G.n → Finset (Fin G.n)) (f g : Fin G.n → Fin 6)
    (hC : ∀ a ∈ U, a ∈ C a ∧ C a ∩ T = {a} ∧ C a ⊆ (A ∪ T) \ (R ∪ L) ∧
      ∀ x ∈ C a, ∀ y ∈ A ∪ T, y ∉ C a → G.graph.Adj x y → y ∈ R ∪ L)
    (hdisj : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → Disjoint (C a) (C b))
    (hf : ∀ x y : Fin G.n, x ∈ A ∪ T → y ∈ A ∪ T → G.graph.Adj x y → f x ≠ f y)
    (hzero : ∀ a ∈ U, f a = 0)
    (hQzero : ∀ y ∈ R ∪ L, f y ≠ 0)
    (hT : ∀ a ∈ T, a ∉ U → f a = g a)
    (hsafe : ∀ a ∈ U, ∀ y ∈ R ∪ L, f y = g a → ∀ x ∈ C a, ¬ G.graph.Adj x y) :
    ∃ d : Fin G.n → Fin 6,
      (∀ x y : Fin G.n, x ∈ A ∪ T → y ∈ A ∪ T → G.graph.Adj x y → d x ≠ d y) ∧
      (∀ a ∈ T, d a = g a) := by
  classical
  let hit (x : Fin G.n) := ∃ a ∈ U, x ∈ C a
  let d (x : Fin G.n) :=
    if h : hit x then (Equiv.swap 0 (g (Classical.choose h))) (f x) else f x
  have hout (x : Fin G.n) (hx : ¬ hit x) : d x = f x := by
    simp only [d, dif_neg hx]
  have hin (a : Fin G.n) (ha : a ∈ U) (x : Fin G.n) (hx : x ∈ C a) :
      d x = (Equiv.swap 0 (g a)) (f x) := by
    have he : hit x := ⟨a, ha, hx⟩
    have hc : Classical.choose he = a := by
      by_contra hn
      have hh := Classical.choose_spec he
      exact (Finset.disjoint_left.mp (hdisj _ hh.1 _ ha hn)) hh.2 hx
    simp only [d, dif_pos he, hc]
  have hQout (y : Fin G.n) (hy : y ∈ R ∪ L) : ¬ hit y := by
    rintro ⟨b, hb, hyb⟩
    exact (Finset.mem_sdiff.mp ((hC b hb).2.2.1 hyb)).2 hy
  have hedge (a : Fin G.n) (ha : a ∈ U) (x y : Fin G.n)
      (hx : x ∈ C a) (hy : y ∈ A ∪ T) (e : G.graph.Adj x y) : d x ≠ d y := by
    have hxH : x ∈ A ∪ T := (Finset.mem_sdiff.mp ((hC a ha).2.2.1 hx)).1
    by_cases hyC : y ∈ C a
    · rw [hin a ha x hx, hin a ha y hyC]
      intro he
      exact hf x y hxH hy e ((Equiv.swap 0 (g a)).injective he)
    · have hyQ := (hC a ha).2.2.2 x hx y hy hyC e
      have hne : f y ≠ g a := fun he => hsafe a ha y hyQ he x hx e
      have hfix : (Equiv.swap 0 (g a)) (f y) = f y :=
        Equiv.swap_apply_of_ne_of_ne (hQzero y hyQ) hne
      rw [hin a ha x hx, hout y (hQout y hyQ)]
      intro he
      exact hf x y hxH hy e ((Equiv.swap 0 (g a)).injective (he.trans hfix.symm))
  refine ⟨d, ?_, ?_⟩
  · intro x y hx hy e
    by_cases hxh : hit x
    · obtain ⟨a, ha, hxa⟩ := hxh
      exact hedge a ha x y hxa hy e
    · by_cases hyh : hit y
      · obtain ⟨b, hb, hyb⟩ := hyh
        exact Ne.symm (hedge b hb y x hyb hx e.symm)
      · rw [hout x hxh, hout y hyh]
        exact hf x y hx hy e
  · intro a ha
    by_cases haU : a ∈ U
    · rw [hin a haU a (hC a haU).1, hzero a haU, Equiv.swap_apply_left]
    · have hna : ¬ hit a := by
        rintro ⟨b, hb, hab⟩
        have hs : a ∈ ({b} : Finset (Fin G.n)) := by
          rw [← (hC b hb).2.1]
          exact Finset.mem_inter.mpr ⟨hab, ha⟩
        have he := Finset.mem_singleton.mp hs
        apply haU
        rwa [he]
      exact (hout a hna).trans (hT a ha haU)
theorem reference_prescription_obstruction (G : Graph) (A B T R L : Finset (Fin G.n))
    (p q z t u v c : Fin G.n) (C : Fin G.n → Finset (Fin G.n))
    (f g : Fin G.n → Fin 6) :
    let U : Finset (Fin G.n) := {u, v, c}
    let F : Finset (Fin 6) := {0, 4, 5}
    let proper := fun S (d : Fin G.n → Fin 6) =>
      ∀ x y : Fin G.n, x ∈ S ∪ T → y ∈ S ∪ T → G.graph.Adj x y → d x ≠ d y
    let fixed := fun (d : Fin G.n → Fin 6) => d p = 1 ∧ d q = 1 ∧ d z = 2 ∧ d t = 3
    G.Separated A B →
    (∀ x : Fin G.n, x ∈ T ↔ x ∉ A ∧ x ∉ B) →
    T = {p, q, z, t, u, v, c} →
    ¬ G.graph.Colorable 6 →
    (∀ a ∈ U, a ∈ C a ∧ C a ∩ T = {a} ∧ C a ⊆ (A ∪ T) \ (R ∪ L) ∧
      ∀ x ∈ C a, ∀ y ∈ A ∪ T, y ∉ C a → G.graph.Adj x y → y ∈ R ∪ L) →
    (∀ a ∈ U, ∀ b ∈ U, a ≠ b → Disjoint (C a) (C b)) →
    proper A f → fixed f →
    (∀ a ∈ U, f a = 0) →
    (∀ y ∈ R, f y = 1 ∨ f y = 4) →
    (∀ y ∈ L, f y = 2 ∨ f y = 3) →
    proper B g → fixed g →
    (∀ b, fixed b → (∀ a ∈ U, b a ∈ F) →
      ∃ d, proper A d ∧ ∀ a a' : Fin G.n, a ∈ T → a' ∈ T →
        (d a = d a' ↔ b a = b a')) →
    (∀ a ∈ U, ∀ y ∈ R ∪ L, f y = g a → f y ≠ 4 →
      ∀ x ∈ C a, ¬ G.graph.Adj x y) →
    False := by
  classical
  intro U F proper fixed hsep hcomp hT hnc hC hdisj hf hff hzero hR hL hg hgf hreal hsafe
  have hglue (d k : Fin G.n → Fin 6) (hd : proper A d) (hk : proper B k)
      (hm : ∀ a b : Fin G.n, a ∈ T → b ∈ T → (d a = d b ↔ k a = k b)) : False := by
    have hA (x : Fin G.n) (hx : x ∉ B) : x ∈ A ∪ T := by
      by_cases ha : x ∈ A
      · exact Finset.mem_union.mpr (Or.inl ha)
      · exact Finset.mem_union.mpr (Or.inr ((hcomp x).mpr ⟨ha, hx⟩))
    have hB (x : Fin G.n) (hx : x ∉ A) : x ∈ B ∪ T := by
      by_cases hb : x ∈ B
      · exact Finset.mem_union.mpr (Or.inl hb)
      · exact Finset.mem_union.mpr (Or.inr ((hcomp x).mpr ⟨hx, hb⟩))
    apply hnc
    exact PaperFour.Glue.partition_glue G 6 A B d k hsep
      (fun x hx y hy e => hd x y (hA x hx) (hA y hy) e)
      (fun x hx y hy e => hk x y (hB x hx) (hB y hy) e)
      (fun x hxa hxb y hya hyb =>
        hm x y ((hcomp x).mpr ⟨hxa, hxb⟩) ((hcomp y).mpr ⟨hya, hyb⟩))
  by_cases hall : F ⊆ U.image g
  · have hUcard : U.card ≤ 3 := by
      have hv : ({v, c} : Finset (Fin G.n)).card ≤ 2 := by
        simpa only [Finset.card_singleton] using (Finset.card_insert_le v ({c} : Finset (Fin G.n)))
      calc
        U.card ≤ ({v, c} : Finset (Fin G.n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ 3 := Nat.add_le_add_right hv 1
    have hFcard : F.card = 3 := by decide
    have heq : F = U.image g := by
      apply Finset.eq_of_subset_of_card_le hall
      rw [hFcard]
      exact Finset.card_image_le.trans hUcard
    obtain ⟨d, hd, hm⟩ := hreal g hgf (fun a ha => heq.symm ▸ Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    exact hglue d g hd hg hm
  have hmissing : ∃ w ∈ F, w ∉ U.image g := by
    by_contra hn
    apply hall
    intro w hw
    by_contra hwu
    exact hn ⟨w, hw, hwu⟩
  obtain ⟨w, hw, hwu⟩ := hmissing
  have hwne : w ≠ 1 ∧ w ≠ 2 ∧ w ≠ 3 := by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h | h <;> subst w <;> decide
  let σ := Equiv.swap (4 : Fin 6) w
  let k (x : Fin G.n) := σ (g x)
  have hk : proper B k := by
    intro x y hx hy e he
    exact hg x y hx hy e (σ.injective he)
  have hσ (i : Fin 6) (hi : i ≠ 4) (hiw : i ≠ w) : σ i = i :=
    Equiv.swap_apply_of_ne_of_ne hi hiw
  have hkf : fixed k := by
    rcases hgf with ⟨hp, hq, hz, ht⟩
    change σ (g p) = 1 ∧ σ (g q) = 1 ∧ σ (g z) = 2 ∧ σ (g t) = 3
    rw [hp, hq, hz, ht]
    have h1 := hσ 1 (by decide) (Ne.symm hwne.1)
    exact ⟨h1, h1, hσ 2 (by decide) (Ne.symm hwne.2.1),
      hσ 3 (by decide) (Ne.symm hwne.2.2)⟩
  have hk4 (a : Fin G.n) (ha : a ∈ U) : k a ≠ 4 := by
    intro he
    have hw4 : σ w = 4 := Equiv.swap_apply_right _ _
    exact hwu (Finset.mem_image.mpr ⟨a, ha, σ.injective (he.trans hw4.symm)⟩)
  have hQ (y : Fin G.n) (hy : y ∈ R ∪ L) :
      f y = 1 ∨ f y = 2 ∨ f y = 3 ∨ f y = 4 := by
    rcases Finset.mem_union.mp hy with hyR | hyL
    · exact (hR y hyR).elim Or.inl (fun he => Or.inr (Or.inr (Or.inr he)))
    · exact (hL y hyL).elim (fun he => Or.inr (Or.inl he))
        (fun he => Or.inr (Or.inr (Or.inl he)))
  have hQzero (y : Fin G.n) (hy : y ∈ R ∪ L) : f y ≠ 0 := by
    rcases hQ y hy with he | he | he | he <;> rw [he] <;> decide
  have hagree (a : Fin G.n) (ha : a ∈ T) (haU : a ∉ U) : f a = k a := by
    rw [hT] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha | ha | hu
    · subst a
      exact hff.1.trans hkf.1.symm
    · subst a
      exact hff.2.1.trans hkf.2.1.symm
    · subst a
      exact hff.2.2.1.trans hkf.2.2.1.symm
    · subst a
      exact hff.2.2.2.trans hkf.2.2.2.symm
    · exact (haU (by simpa only [U, Finset.mem_insert, Finset.mem_singleton] using hu)).elim
  have hksafe (a : Fin G.n) (ha : a ∈ U) (y : Fin G.n) (hy : y ∈ R ∪ L)
      (he : f y = k a) : ∀ x ∈ C a, ¬ G.graph.Adj x y := by
    have hf4 : f y ≠ 4 := he.trans_ne (hk4 a ha)
    have hfw : f y ≠ w := by
      rcases hQ y hy with h | h | h | h
      · exact h.trans_ne (Ne.symm hwne.1)
      · exact h.trans_ne (Ne.symm hwne.2.1)
      · exact h.trans_ne (Ne.symm hwne.2.2)
      · exact (hf4 h).elim
    exact hsafe a ha y hy (σ.injective ((hσ (f y) hf4 hfw).trans he)) hf4
  obtain ⟨d, hd, hdk⟩ :=
    reference_repaint G A T U R L C f k hC hdisj hf hzero hQzero hagree hksafe
  exact hglue d k hd hk (fun a b ha hb => by rw [hdk a ha, hdk b hb])
theorem reference_walk_first_split (G : Graph) {a b : Fin G.n}
    (l : G.graph.Walk a b) (hab : a ≠ b) (hl : l.IsPath) :
    let L := l.support.toFinset
    let conn := fun (S : Finset (Fin G.n)) =>
      ∀ x ∈ S, ∀ y ∈ S, Within G.graph (fun w => w ∈ S) x y
    let touch := fun (S J : Finset (Fin G.n)) =>
      ∃ x ∈ S, ∃ y ∈ J, G.graph.Adj x y
    ({a} : Finset (Fin G.n)) ∪ L.erase a = L ∧
      Disjoint ({a} : Finset (Fin G.n)) (L.erase a) ∧
      a ∈ ({a} : Finset (Fin G.n)) ∧ b ∈ L.erase a ∧
      conn {a} ∧ conn (L.erase a) ∧ touch {a} (L.erase a) := by
  classical
  have hcons {i j k : Fin G.n} (e : G.graph.Adj i j) (w : G.graph.Walk j k) :
      (SimpleGraph.Walk.cons e w).support.toFinset = insert i w.support.toFinset := by
    simp
  have hstart {i j : Fin G.n} (w : G.graph.Walk i j) : i ∈ w.support.toFinset := by
    cases w <;> simp
  have hend {i j : Fin G.n} (w : G.graph.Walk i j) : j ∈ w.support.toFinset := by
    induction w with
    | nil => simp
    | cons e w ih =>
        rw [hcons e w]
        exact Finset.mem_insert_of_mem ih
  have hroot {i j : Fin G.n} (w : G.graph.Walk i j) :
      ∀ x ∈ w.support.toFinset, Within G.graph (fun y => y ∈ w.support.toFinset) i x := by
    induction w with
    | @nil i =>
        intro x hx
        have he : x = i := by simpa using hx
        subst x
        exact Within.refl hx
    | @cons i j k e w ih =>
        intro x hx
        rw [hcons e w] at hx ⊢
        have hi : i ∈ insert i w.support.toFinset := Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hx with he | hxw
        · subst x
          exact Within.refl hi
        · have hij : Within G.graph (fun y => y ∈ insert i w.support.toFinset) i j :=
            Within.step (Within.refl hi) e (Finset.mem_insert_of_mem (hstart w))
          exact hij.trans ((ih x hxw).mono (fun _ hy => Finset.mem_insert_of_mem hy))
  cases l with
  | nil => exact (hab rfl).elim
  | @cons a j b e w =>
      intro L conn touch
      have hn : (SimpleGraph.Walk.cons e w).support.Nodup := by
        first
        | exact hl.support_nodup
        | exact hl.nodup_support
        | exact hl
        | exact SimpleGraph.Walk.isPath_def.mp hl
      have hnot : a ∉ w.support.toFinset := by
        have hnot' : a ∉ w.support := (List.nodup_cons.mp hn).1
        simpa using hnot'
      have hL : L = insert a w.support.toFinset := hcons e w
      have he : L.erase a = w.support.toFinset := by
        apply Finset.ext
        intro x
        rw [hL, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hne, heq | hm⟩
          · exact (hne heq).elim
          · exact hm
        · intro hx
          refine ⟨?_, Or.inr hx⟩
          intro hxa
          exact hnot (hxa ▸ hx)
      refine ⟨?_, ?_, Finset.mem_singleton_self a, ?_, ?_, ?_, ?_⟩
      · rw [he, hL]
        apply Finset.ext
        intro x
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      · rw [Finset.disjoint_left]
        intro x hx hy
        exact (Finset.mem_erase.mp hy).1 (Finset.mem_singleton.mp hx)
      · rw [he]
        exact hend w
      · intro x hx y hy
        have hxa := Finset.mem_singleton.mp hx
        have hya := Finset.mem_singleton.mp hy
        subst x
        subst y
        exact Within.refl hx
      · rw [he]
        intro x hx y hy
        exact (hroot w x hx).reverse.trans (hroot w y hy)
      · exact ⟨a, Finset.mem_singleton_self a, j, he.symm ▸ hstart w, e⟩
theorem reference_extreme_prescriptions (G : Graph) (A B T R : Finset (Fin G.n))
    (p q z t u v c : Fin G.n) (l : G.graph.Walk z t) (f : Fin G.n → Fin 6) :
    let L := l.support.toFinset
    let U : Finset (Fin G.n) := {u, v, c}
    let M := (A ∪ T) \ (R ∪ L)
    let C := fun a => M.filter (fun w => Within G.graph (fun b => b ∈ M) a w)
    let conn := fun (S : Finset (Fin G.n)) =>
      ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b
    let touch := fun (S J : Finset (Fin G.n)) =>
      ∃ a ∈ S, ∃ b ∈ J, G.graph.Adj a b
    let profile := fun (X Y : Finset (Fin G.n)) =>
      ∃ g : Fin G.n → Fin 6,
        (∀ a b : Fin G.n, a ∈ B ∪ T → b ∈ B ∪ T → G.graph.Adj a b → g a ≠ g b) ∧
        (g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ g t = 3) ∧
        ∀ a ∈ U, (g a = 1 → ¬ touch (C a) R) ∧
          (g a = 2 → ¬ touch (C a) X) ∧ (g a = 3 → ¬ touch (C a) Y)
    SevenColour.CriticalAt 6 G →
    G.Separated A B →
    (∀ w : Fin G.n, w ∈ T ↔ w ∉ A ∧ w ∉ B) →
    A.Nonempty →
    [p, q, z, t, u, v, c].Nodup →
    T = {p, q, z, t, u, v, c} →
    l.IsPath →
    R ⊆ A ∪ T →
    L ⊆ (A ∪ T) \ R →
    R ∩ T = {p, q} →
    L ∩ T = {z, t} →
    conn R →
    (∀ a b : Fin G.n, a ∈ A ∪ T → b ∈ A ∪ T → G.graph.Adj a b → f a ≠ f b) →
    f p = f q →
    (∀ a ∈ U, f a = 0) →
    (G.graph.Adj z p ∨ G.graph.Adj z q) →
    (G.graph.Adj t p ∨ G.graph.Adj t q) →
    profile {z} (L.erase z) ∧ profile (L.erase t) {t} := by
  classical
  intro L U M C conn touch profile hc hsep hcomp hA hnd hT hl hR hL hRT hLT
    hconn hf hpqf hfU hzp htp
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, not_false_eq_true, List.nodup_nil, and_true] at hnd
  rcases hnd with
    ⟨⟨hpq, hpz, hpt, hpu, hpv, hpc⟩, ⟨hqz, hqt, hqu, hqv, hqc⟩,
      ⟨hzt, hzu, hzv, hzc⟩, ⟨htu, htv, htc⟩, ⟨huv, huc⟩, hvc⟩
  have hnd4 : [p, q, z, t].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hpq, hpz, hpt⟩, ⟨hqz, hqt⟩, hzt⟩
  have hTU : T = U ∪ {p, q, z, t} := by
    rw [hT]
    apply Finset.ext
    intro x
    simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      or_assoc, or_comm, or_left_comm]
  have hUdis : Disjoint U ({p, q, z, t} : Finset (Fin G.n)) := by
    rw [Finset.disjoint_left]
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with h | h | h
    · subst x
      simp [Ne.symm hpu, Ne.symm hqu, Ne.symm hzu, Ne.symm htu]
    · subst x
      simp [Ne.symm hpv, Ne.symm hqv, Ne.symm hzv, Ne.symm htv]
    · subst x
      simp [Ne.symm hpc, Ne.symm hqc, Ne.symm hzc, Ne.symm htc]
  have hUind : G.graph.IsIndepSet (↑U : Set (Fin G.n)) := by
    intro x hx y hy _ e
    have hxT : x ∈ T := by rw [hTU]; exact Finset.mem_union.mpr (Or.inl hx)
    have hyT : y ∈ T := by rw [hTU]; exact Finset.mem_union.mpr (Or.inl hy)
    exact hf x y (Finset.mem_union.mpr (Or.inr hxT)) (Finset.mem_union.mpr (Or.inr hyT))
      e ((hfU x hx).trans (hfU y hy).symm)
  have hpT : p ∈ A ∪ T := Finset.mem_union.mpr (Or.inr (by rw [hT]; simp))
  have hqT : q ∈ A ∪ T := Finset.mem_union.mpr (Or.inr (by rw [hT]; simp))
  have hnpq : ¬ G.graph.Adj p q := fun e => hf p q hpT hqT e hpqf
  have prescribe (X Y : Finset (Fin G.n)) (hXY : X ∪ Y = L)
      (hd : Disjoint X Y) (hzX : z ∈ X) (htY : t ∈ Y)
      (hX : conn X) (hY : conn Y) (he : touch X Y) : profile X Y := by
    obtain ⟨g, hg, hgq, hgzp, hgzt, hgtp, _, havoid⟩ :=
      PaperFour.OrderingOwnedSplitPrescription.ordering_owned_split_prescription
        G T A B U R L X Y p q z t hc hsep hcomp hA hnd4 hTU hUdis hUind hnpq
        hR hL hRT hLT hconn hXY hd hzX htY hX hY he hzp
    let e₁ := Equiv.swap (g p) (1 : Fin 6)
    have h₁p : e₁ (g p) = 1 := Equiv.swap_apply_left _ _
    have h₁z : e₁ (g z) ≠ 1 := fun h => hgzp (e₁.injective (h.trans h₁p.symm))
    let e₂ := Equiv.swap (e₁ (g z)) (2 : Fin 6)
    let e₁₂ := e₁.trans e₂
    have h₁₂p : e₁₂ (g p) = 1 := by
      change e₂ (e₁ (g p)) = 1
      rw [h₁p]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h₁z) (by decide)
    have h₁₂z : e₁₂ (g z) = 2 := Equiv.swap_apply_left _ _
    have ht1 : e₁₂ (g t) ≠ 1 := fun h =>
      hgtp htp (e₁₂.injective (h.trans h₁₂p.symm))
    have ht2 : e₁₂ (g t) ≠ 2 := fun h =>
      hgzt (e₁₂.injective (h.trans h₁₂z.symm)).symm
    let e₃ := Equiv.swap (e₁₂ (g t)) (3 : Fin 6)
    let E := e₁₂.trans e₃
    let d (a : Fin G.n) := E (g a)
    have hdp : d p = 1 := by
      change e₃ (e₁₂ (g p)) = 1
      rw [h₁₂p]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm ht1) (by decide)
    have hdz : d z = 2 := by
      change e₃ (e₁₂ (g z)) = 2
      rw [h₁₂z]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm ht2) (by decide)
    have hdt : d t = 3 := Equiv.swap_apply_left _ _
    refine ⟨d, ?_, ⟨hdp, (congrArg E hgq).symm.trans hdp, hdz, hdt⟩, ?_⟩
    · intro a b ha hb edge h
      exact hg a ha b hb edge (E.injective h)
    · intro a ha
      obtain ⟨hr, hx, hy⟩ := havoid a ha
      exact ⟨fun h => hr (E.injective (h.trans hdp.symm)),
        fun h => hx (E.injective (h.trans hdz.symm)),
        fun h => hy (E.injective (h.trans hdt.symm))⟩
  constructor
  · obtain ⟨hXY, hd, hzX, htY, hX, hY, he⟩ := reference_walk_first_split G l hzt hl
    exact prescribe {z} (L.erase z) hXY hd hzX htY hX hY he
  · have hrev : l.reverse.IsPath := by
      first
      | exact hl.reverse
      | exact SimpleGraph.Walk.isPath_reverse.mpr hl
    have hs : l.reverse.support.toFinset = L := by
      apply Finset.ext
      intro x
      simp [L, SimpleGraph.Walk.support_reverse]
    obtain ⟨hYX, hd, htY, hzX, hY, hX, he⟩ :=
      reference_walk_first_split G l.reverse (Ne.symm hzt) hrev
    rw [hs] at hYX hd hzX hX he
    apply prescribe (L.erase t) {t} ((Finset.union_comm _ _).trans hYX) hd.symm hzX htY hX hY
    obtain ⟨a, ha, b, hb, edge⟩ := he
    exact ⟨b, hb, a, ha, edge.symm⟩
theorem reference_extreme_contacts (G : Graph) (B T R L : Finset (Fin G.n))
    (z t u v c h : Fin G.n) (C : Fin G.n → Finset (Fin G.n))
    (f g k : Fin G.n → Fin 6) :
    let U : Finset (Fin G.n) := {u, v, c}
    let touch := fun (S J : Finset (Fin G.n)) =>
      ∃ x ∈ S, ∃ y ∈ J, G.graph.Adj x y
    let safe := fun (d : Fin G.n → Fin 6) =>
      ∀ a ∈ U, ∀ y ∈ R ∪ L, f y = d a → f y ≠ 4 →
        ∀ x ∈ C a, ¬ G.graph.Adj x y
    (∀ a ∈ U, a ∈ T) →
    z ∈ T → t ∈ T →
    f z = 2 → f t = 3 →
    (∀ y ∈ R, f y = 1 ∨ f y = 4) →
    (∀ y ∈ L, f y = 2 ∨ f y = 3) →
    (∀ a b : Fin G.n, a ∈ B ∪ T → b ∈ B ∪ T → G.graph.Adj a b → g a ≠ g b) →
    (∀ a b : Fin G.n, a ∈ B ∪ T → b ∈ B ∪ T → G.graph.Adj a b → k a ≠ k b) →
    g z = 2 → k t = 3 →
    G.graph.Adj u t →
    h ∈ U →
    (∀ a ∈ U, G.graph.Adj z a ↔ a ≠ h) →
    ¬ touch (C c) (L.erase z) →
    (∀ a ∈ U, (g a = 1 → ¬ touch (C a) R) ∧
      (g a = 2 → ¬ touch (C a) {z}) ∧ (g a = 3 → ¬ touch (C a) (L.erase z))) →
    (∀ a ∈ U, (k a = 1 → ¬ touch (C a) R) ∧
      (k a = 2 → ¬ touch (C a) (L.erase t)) ∧ (k a = 3 → ¬ touch (C a) {t})) →
    ¬ safe g → ¬ safe k →
    h ∈ ({u, v} : Finset (Fin G.n)) ∧ g h = 2 ∧ touch (C h) (L.erase t) ∧
      k v = 3 ∧ touch (C v) (L.erase z) := by
  classical
  intro U touch safe hUT hzT htT hfz hft hR hL hg hk hgz hkt hut hh hza hCcz
    hgavoid hkavoid hng hnk
  have witness (d : Fin G.n → Fin 6) (hn : ¬ safe d)
      (havoid : ∀ a ∈ U, d a = 1 → ¬ touch (C a) R) :
      ∃ a ∈ U, ∃ x ∈ C a, ∃ y ∈ L, f y = d a ∧ G.graph.Adj x y := by
    have hw : ∃ a ∈ U, ∃ y ∈ R ∪ L, f y = d a ∧ f y ≠ 4 ∧
        ∃ x ∈ C a, G.graph.Adj x y := by
      by_contra hn'
      apply hn
      intro a ha y hy he h4 x hx edge
      exact hn' ⟨a, ha, y, hy, he, h4, x, hx, edge⟩
    obtain ⟨a, ha, y, hy, he, h4, x, hx, edge⟩ := hw
    rcases Finset.mem_union.mp hy with hyR | hyL
    · have h1 := (hR y hyR).resolve_right h4
      exact (havoid a ha (he.symm.trans h1) ⟨x, hx, y, hyR, edge⟩).elim
    · exact ⟨a, ha, x, hx, y, hyL, he, edge⟩
  have hEarly : g h = 2 ∧ touch (C h) (L.erase z) ∧ touch (C h) (L.erase t) := by
    obtain ⟨a, ha, x, hx, y, hy, he, edge⟩ :=
      witness g hng (fun a ha => (hgavoid a ha).1)
    rcases hL y hy with h2 | h3
    · have ha2 := he.symm.trans h2
      have hah : a = h := by
        by_contra hne
        have e := (hza a ha).mpr hne
        exact hg z a (Finset.mem_union.mpr (Or.inr hzT))
          (Finset.mem_union.mpr (Or.inr (hUT a ha))) e (hgz.trans ha2.symm)
      have hyz : y ≠ z := fun heq =>
        (hgavoid a ha).2.1 ha2 ⟨x, hx, y, Finset.mem_singleton.mpr heq, edge⟩
      have hyt : y ≠ t := by
        intro heq
        rw [heq, hft] at h2
        exact (by decide : (3 : Fin 6) ≠ 2) h2
      subst a
      exact ⟨ha2, ⟨x, hx, y, Finset.mem_erase.mpr ⟨hyz, hy⟩, edge⟩,
        ⟨x, hx, y, Finset.mem_erase.mpr ⟨hyt, hy⟩, edge⟩⟩
    · have hyz : y ≠ z := by
        intro heq
        rw [heq, hfz] at h3
        exact (by decide : (2 : Fin 6) ≠ 3) h3
      exact ((hgavoid a ha).2.2 (he.symm.trans h3)
        ⟨x, hx, y, Finset.mem_erase.mpr ⟨hyz, hy⟩, edge⟩).elim
  have hhUV : h ∈ ({u, v} : Finset (Fin G.n)) := by
    have hhc : h ≠ c := by
      intro heq
      exact hCcz (heq ▸ hEarly.2.1)
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hh
    exact Finset.mem_insert.mpr (hh.imp_right (fun hr =>
      Finset.mem_singleton.mpr (hr.resolve_right hhc)))
  have hLate : k v = 3 ∧ touch (C v) (L.erase z) := by
    obtain ⟨a, ha, x, hx, y, hy, he, edge⟩ :=
      witness k hnk (fun a ha => (hkavoid a ha).1)
    rcases hL y hy with h2 | h3
    · have hyt : y ≠ t := by
        intro heq
        rw [heq, hft] at h2
        exact (by decide : (3 : Fin 6) ≠ 2) h2
      exact ((hkavoid a ha).2.1 (he.symm.trans h2)
        ⟨x, hx, y, Finset.mem_erase.mpr ⟨hyt, hy⟩, edge⟩).elim
    · have ha3 := he.symm.trans h3
      have hyz : y ≠ z := by
        intro heq
        rw [heq, hfz] at h3
        exact (by decide : (2 : Fin 6) ≠ 3) h3
      have htouch : touch (C a) (L.erase z) :=
        ⟨x, hx, y, Finset.mem_erase.mpr ⟨hyz, hy⟩, edge⟩
      have hau : a ≠ u := by
        intro heq
        exact hk a t (Finset.mem_union.mpr (Or.inr (hUT a ha)))
          (Finset.mem_union.mpr (Or.inr htT)) (heq.symm ▸ hut) (ha3.trans hkt.symm)
      have hac : a ≠ c := fun heq => hCcz (heq ▸ htouch)
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at ha
      have hav : a = v := (ha.resolve_left hau).resolve_right hac
      exact ⟨hav ▸ ha3, hav ▸ htouch⟩
  exact ⟨hhUV, hEarly.1, hEarly.2.2, hLate.1, hLate.2⟩
theorem reference_rename_two (a b i : Fin 6) (hi : i = 0 ∨ i = 5)
    (ha2 : a ≠ 2) (ha3 : a ≠ 3) :
    ∃ E : Equiv.Perm (Fin 6), E 1 = 1 ∧ E 2 = 2 ∧ E 3 = 3 ∧
      (E a = 1 ∨ E a = i) ∧ E b ≠ 4 := by
  let j : Fin 6 := if i = 0 then 5 else 0
  have hnum : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 ∧
      j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3 ∧ j ≠ 4 ∧ i ≠ j := by
    rcases hi with h | h <;> subst i
    · change (0 : Fin 6) ≠ 1 ∧ (0 : Fin 6) ≠ 2 ∧ (0 : Fin 6) ≠ 3 ∧
        (0 : Fin 6) ≠ 4 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3 ∧ j ≠ 4 ∧ (0 : Fin 6) ≠ j
      simp only [j, if_pos rfl]
      decide
    · have h50 : (5 : Fin 6) ≠ 0 := by decide
      simp only [j, if_neg h50]
      decide
  obtain ⟨hi1, hi2, hi3, hi4, hj1, hj2, hj3, hj4, hij⟩ := hnum
  let E₁ : Equiv.Perm (Fin 6) := if a = 1 then Equiv.refl _ else Equiv.swap a i
  have hE₁ (r : Fin 6) (hra : r ≠ a) (hri : r ≠ i) : E₁ r = r := by
    by_cases h : a = 1
    · simp [E₁, h]
    · simp only [E₁, if_neg h]
      exact Equiv.swap_apply_of_ne_of_ne hra hri
  have h₁1 : E₁ 1 = 1 := by
    by_cases h : a = 1
    · simp [E₁, h]
    · exact hE₁ 1 (Ne.symm h) (Ne.symm hi1)
  have h₁a : E₁ a = 1 ∨ E₁ a = i := by
    by_cases h : a = 1
    · exact Or.inl (h ▸ h₁1)
    · right
      simp only [E₁, if_neg h, Equiv.swap_apply_left]
  let E₂ : Equiv.Perm (Fin 6) :=
    if E₁ b = 4 then Equiv.swap 4 j else Equiv.refl _
  have hE₂ (r : Fin 6) (hr4 : r ≠ 4) (hrj : r ≠ j) : E₂ r = r := by
    by_cases h : E₁ b = 4
    · simp only [E₂, if_pos h]
      exact Equiv.swap_apply_of_ne_of_ne hr4 hrj
    · simp [E₂, h]
  have h₂1 := hE₂ 1 (by decide) (Ne.symm hj1)
  have h₂2 := hE₂ 2 (by decide) (Ne.symm hj2)
  have h₂3 := hE₂ 3 (by decide) (Ne.symm hj3)
  refine ⟨E₁.trans E₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg E₂ h₁1).trans h₂1
  · exact (congrArg E₂ (hE₁ 2 (Ne.symm ha2) (Ne.symm hi2))).trans h₂2
  · exact (congrArg E₂ (hE₁ 3 (Ne.symm ha3) (Ne.symm hi3))).trans h₂3
  · exact h₁a.imp (fun h => (congrArg E₂ h).trans h₂1)
      (fun h => (congrArg E₂ h).trans (hE₂ i hi4 hij))
  · change E₂ (E₁ b) ≠ 4
    by_cases h : E₁ b = 4
    · have he : E₂ (E₁ b) = j := by
        simp only [E₂, if_pos h, h, Equiv.swap_apply_left]
      exact he.trans_ne hj4
    · simpa only [E₂, if_neg h, Equiv.refl_apply] using h

theorem reference_late_ownership {α : Type*} [DecidableEq α]
    (p q z t u v c : α) (k : α → Fin 6)
    (hp : k p = 1) (hq : k q = 1) (hz : k z = 2)
    (ht : k t = 3) (hv : k v = 3) (hc : k c = 3)
    (hu1 : k u ≠ 1) (hu2 : k u ≠ 2) (hu3 : k u ≠ 3) :
    ∀ a b : α, a ∈ ({p, q, z, t, u, v, c} : Finset α) →
      b ∈ ({p, q, z, t, u, v, c} : Finset α) →
      (k a = k b ↔ a = b ∨
        (a ∈ ({t, v, c} : Finset α) ∧ b ∈ ({t, v, c} : Finset α)) ∨
        (a ∈ ({p, q} : Finset α) ∧ b ∈ ({p, q} : Finset α))) := by
  have classify (a : α) (ha : a ∈ ({p, q, z, t, u, v, c} : Finset α)) :
      (k a = 1 ∨ k a = 3 ∨ k a = 2 ∨ k a = k u) ∧
      (k a = 1 → a ∈ ({p, q} : Finset α)) ∧
      (k a = 3 → a ∈ ({t, v, c} : Finset α)) ∧
      (k a = 2 → a = z) ∧ (k a = k u → a = u) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h | h | h | h | h <;> subst a <;>
      simp [hp, hq, hz, ht, hv, hc, hu1, hu2, hu3, Ne.symm hu1, Ne.symm hu2, Ne.symm hu3]
  have hP (a : α) (ha : a ∈ ({p, q} : Finset α)) : k a = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h <;> subst a <;> assumption
  have hV (a : α) (ha : a ∈ ({t, v, c} : Finset α)) : k a = 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h <;> subst a <;> assumption
  intro a b ha hb
  obtain ⟨hval, ha1, ha3, ha2, hau⟩ := classify a ha
  obtain ⟨_, hb1, hb3, hb2, hbu⟩ := classify b hb
  constructor
  · intro he
    rcases hval with h | h | h | h
    · exact Or.inr (Or.inr ⟨ha1 h, hb1 (he.symm.trans h)⟩)
    · exact Or.inr (Or.inl ⟨ha3 h, hb3 (he.symm.trans h)⟩)
    · exact Or.inl ((ha2 h).trans (hb2 (he.symm.trans h)).symm)
    · exact Or.inl ((hau h).trans (hbu (he.symm.trans h)).symm)
  · rintro (h | ⟨haV, hbV⟩ | ⟨haP, hbP⟩)
    · exact congrArg k h
    · exact (hV a haV).trans (hV b hbV).symm
    · exact (hP a haP).trans (hP b hbP).symm
theorem transfer_joint_reference_from_actual_extreme_minors : ∀ (G : Graph) (A B T R : Finset (Fin G.n)) (p q z t u v c h : Fin G.n) (l : G.graph.Walk z t) (f : Fin G.n → Fin 6), let H := A ∪ T; let L := l.support.toFinset; let U : Finset (Fin G.n) := {u,v,c}; let V : Finset (Fin G.n) := {t,v,c}; let P : Finset (Fin G.n) := {p,q}; let M := H \ (R ∪ L); let C := fun (a : Fin G.n) => M.filter (fun (w : Fin G.n) => Within G.graph (fun (b : Fin G.n) => b ∈ M) a w); let proper := fun (F : Finset (Fin G.n)) (d : Fin G.n → Fin 6) => ∀ a b : Fin G.n, a ∈ F ∪ T → b ∈ F ∪ T → G.graph.Adj a b → d a ≠ d b; let fixed := fun (d : Fin G.n → Fin 6) => d p = 1 ∧ d q = 1 ∧ d z = 2 ∧ d t = 3; let fresh := fun (i : Fin 6) => i ∈ ({0,4,5} : Finset (Fin 6)); let touch := fun (F J : Finset (Fin G.n)) => ∃ a b : Fin G.n, a ∈ F ∧ b ∈ J ∧ G.graph.Adj a b; let own := ∃ g : Fin G.n → Fin 6, proper B g ∧ ∀ a b : Fin G.n, a ∈ T → b ∈ T → (g a = g b ↔ a = b ∨ (a ∈ V ∧ b ∈ V) ∨ (a ∈ P ∧ b ∈ P)); SevenColour.CriticalAt 6 G → A.Nonempty → B.Nonempty → G.Separated A B → (∀ w : Fin G.n, w ∈ T ↔ w ∉ A ∧ w ∉ B) → [p,q,z,t,u,v,c].Nodup → T = {p,q,z,t,u,v,c} → (∀ I : Finset (Fin G.n), I ⊆ T → G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → l.IsPath → R ⊆ H → L ⊆ H \ R → R ∩ T = P → L ∩ T = {z,t} → (∀ a b : Fin G.n, a ∈ R → b ∈ R → Within G.graph (fun (w : Fin G.n) => w ∈ R) a b) → proper A f → fixed f → (∀ a : Fin G.n, a ∈ U → f a = 0) → (∀ a : Fin G.n, a ∈ R → f a = 1 ∨ f a = 4) → (∀ a : Fin G.n, a ∈ L → f a = 2 ∨ f a = 3) → (U.image C).card = 3 → touch {z} P → touch {t} P → touch {u} P → G.graph.Adj u t → ¬ G.graph.Adj v t → ¬ G.graph.Adj c t → h ∈ U → (∀ a : Fin G.n, a ∈ U → (G.graph.Adj z a ↔ a ≠ h)) → ¬ touch (C c) (L.erase z) → ¬ own → (∀ b : Fin G.n → Fin 6, fixed b → (∀ a : Fin G.n, a ∈ U → fresh (b a)) → ∃ d : Fin G.n → Fin 6, proper A d ∧ ∀ a a' : Fin G.n, a ∈ T → a' ∈ T → (d a = d a' ↔ b a = b a')) → h ∈ ({u,v} : Finset (Fin G.n)) ∧ ∃ d : Fin G.n → Fin 6, proper A d ∧ fixed d ∧ (∀ a : Fin G.n, a ∈ R ∪ L → d a = f a) ∧ d h = 0 ∧ d c = 5 ∧ (∀ a : Fin G.n, a ∈ ({u,v} : Finset (Fin G.n)) → a ≠ h → d a = 5) ∧ Within G.graph (fun (a : Fin G.n) => a ∈ H \ (R ∪ C c) ∧ (d a = 2 ∨ d a = 0)) z h ∧ Within G.graph (fun (a : Fin G.n) => a ∈ H \ (R ∪ C c) ∧ (d a = 3 ∨ d a = d v)) t v := by
  classical
  intro G A B T R p q z t u v c h l f H L U V P M C proper fixed fresh touch own
    hc hA _hB hsep hcomp hnd hT _hind hl hR hL hRT hLT hconn hf hff
    hfU hfR hfL himage hzP htP huP hut _hvt _hct hh hza hCc hno hreal
  have hnc : ¬ G.graph.Colorable 6 := by
    first
    | exact hc.1
    | exact hc.not_colorable
    | exact hc.noncolorable
    | exact?
  let touch' (S J : Finset (Fin G.n)) := ∃ x ∈ S, ∃ y ∈ J, G.graph.Adj x y
  have hCc' : ¬ touch' (C c) (L.erase z) := by
    rintro ⟨x, hx, y, hy, e⟩
    exact hCc ⟨x, y, hx, hy, e⟩
  have toP (a : Fin G.n) (ha : touch {a} P) :
      G.graph.Adj a p ∨ G.graph.Adj a q := by
    obtain ⟨x, y, hx, hy, e⟩ := ha
    have hxa : x = a := Finset.mem_singleton.mp hx
    subst x
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hyp | hyq
    · left
      rwa [hyp] at e
    · right
      rwa [hyq] at e
  obtain ⟨hC, hdisj⟩ := reference_component_data G A T R L p q z t u v c hnd hT hRT hLT himage
  obtain ⟨⟨g, hg, hgf, hgavoid⟩, ⟨k, hk, hkf, hkavoid⟩⟩ :=
    reference_extreme_prescriptions G A B T R p q z t u v c l f hc hsep hcomp hA hnd hT
      hl hR hL hRT hLT (fun a ha b hb => hconn a b ha hb) hf
      (hff.1.trans hff.2.1.symm) hfU (toP z hzP) (toP t htP)
  have hUT (a : Fin G.n) (ha : a ∈ U) : a ∈ T := by
    rw [hT]
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    exact Or.inr (Or.inr (Or.inr (Or.inr ha)))
  have hzT : z ∈ T := by rw [hT]; simp
  have htT : t ∈ T := by rw [hT]; simp
  have huU : u ∈ U := by simp [U]
  have hcU : c ∈ U := by simp [U]
  have inB (a : Fin G.n) (ha : a ∈ T) : a ∈ B ∪ T :=
    Finset.mem_union.mpr (Or.inr ha)
  have reject (e : Fin G.n → Fin 6) (he : proper B e) (hef : fixed e) :=
    reference_prescription_obstruction G A B T R L p q z t u v c C f e hsep hcomp hT
      hnc hC hdisj hf hff hfU hfR hfL he hef hreal
  obtain ⟨hhUV, hgh, hhContact, hkv, hvContact⟩ :=
    reference_extreme_contacts G B T R L z t u v c h C f g k hUT hzT htT
      hff.2.2.1 hff.2.2.2 hfR hfL hg hk hgf.2.2.1 hkf.2.2.2 hut hh hza hCc'
      hgavoid hkavoid (reject g hg hgf) (reject k hk hkf)
  have hn := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, not_false_eq_true, List.nodup_nil, and_true] at hn
  obtain ⟨_, _, _, _, ⟨huv, huc⟩, hvc⟩ := hn
  let b := if h = u then v else u
  have hbU : b ∈ U := by by_cases he : h = u <;> simp [b, U, he]
  have hbh : b ≠ h := by
    by_cases he : h = u
    · simp [b, he, Ne.symm huv]
    · simp [b, he, Ne.symm he]
  have hch : c ≠ h := by
    rcases Finset.mem_insert.mp hhUV with he | he
    · rw [he]
      exact Ne.symm huc
    · rw [Finset.mem_singleton.mp he]
      exact Ne.symm hvc
  have noTwo (d : Fin G.n → Fin 6) (hd : proper B d) (hdz : d z = 2)
      (a : Fin G.n) (ha : a ∈ U) (hah : a ≠ h) : d a ≠ 2 := by
    intro he
    exact hd z a (inB z hzT) (inB a (hUT a ha)) ((hza a ha).mpr hah) (hdz.trans he.symm)
  have hgb2 := noTwo g hg hgf.2.2.1 b hbU hbh
  have hgc2 := noTwo g hg hgf.2.2.1 c hcU hch
  have hkc2 := noTwo k hk hkf.2.2.1 c hcU hch
  have hgb3 : g b ≠ 3 := by
    intro he
    by_cases hu : h = u
    · have hbv : b = v := by simp [b, hu]
      exact (hgavoid b hbU).2.2 he (hbv.symm ▸ hvContact)
    · have hbu : b = u := by simp [b, hu]
      exact hg b t (inB b (hUT b hbU)) (inB t htT) (hbu.symm ▸ hut)
        (he.trans hgf.2.2.2.symm)
  have huContact : touch' (C u) R := by
    obtain ⟨x, y, hx, hy, e⟩ := huP
    have hxu := Finset.mem_singleton.mp hx
    subst x
    have hy' : y ∈ R ∩ T := by rw [hRT]; exact hy
    exact ⟨u, (hC u huU).1, y, (Finset.mem_inter.mp hy').1, e⟩
  have hku1 : k u ≠ 1 := fun he => (hkavoid u huU).1 he huContact
  have hku2 : k u ≠ 2 := by
    by_cases he : u = h
    · intro hu2
      exact (hkavoid u huU).2.1 hu2 (he.symm ▸ hhContact)
    · exact noTwo k hk hkf.2.2.1 u huU he
  have hku3 : k u ≠ 3 := fun he =>
    hk u t (inB u (hUT u huU)) (inB t htT) hut (he.trans hkf.2.2.2.symm)
  have hkc3 : k c ≠ 3 := by
    intro he
    apply hno
    refine ⟨k, hk, ?_⟩
    intro a a' ha ha'
    rw [hT] at ha ha'
    exact reference_late_ownership p q z t u v c k hkf.1 hkf.2.1 hkf.2.2.1
      hkf.2.2.2 hkv he hku1 hku2 hku3 a a' ha ha'
  let i : Fin 6 := if h = u then 0 else 5
  have hi : i = 0 ∨ i = 5 := by by_cases he : h = u <;> simp [i, he]
  obtain ⟨E, hE1, hE2, hE3, hgb', hgc4'⟩ :=
    reference_rename_two (g b) (g c) 5 (Or.inr rfl) hgb2 hgb3
  obtain ⟨F, hF1, hF2, hF3, hku', hkc4'⟩ :=
    reference_rename_two (k u) (k c) i hi hku2 hku3
  let g' (a : Fin G.n) := E (g a)
  let k' (a : Fin G.n) := F (k a)
  have renProper (D : Equiv.Perm (Fin 6)) (d : Fin G.n → Fin 6)
      (hd : proper B d) : proper B (fun a => D (d a)) := by
    intro x y hx hy e he
    exact hd x y hx hy e (D.injective he)
  have renFixed (D : Equiv.Perm (Fin 6)) (d : Fin G.n → Fin 6)
      (hd : fixed d) (h1 : D 1 = 1) (h2 : D 2 = 2) (h3 : D 3 = 3) :
      fixed (fun a => D (d a)) :=
    ⟨(congrArg D hd.1).trans h1, (congrArg D hd.2.1).trans h1,
      (congrArg D hd.2.2.1).trans h2, (congrArg D hd.2.2.2).trans h3⟩
  have hku'' : k' u = i :=
    hku'.resolve_left (fun he => hku1 (F.injective (he.trans hF1.symm)))
  have palette (s : Fin 6) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by
    fin_cases s <;> decide
  have hgc' : g' c ∈ ({0, 1, 3, 5} : Finset (Fin 6)) := by
    have hn2 : g' c ≠ 2 := fun he => hgc2 (E.injective (he.trans hE2.symm))
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases palette (g' c) with he | he | he | he | he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact (hn2 he).elim
    · exact Or.inr (Or.inr (Or.inl he))
    · exact (hgc4' he).elim
    · exact Or.inr (Or.inr (Or.inr he))
  have hkc' : k' c ∈ ({0, 1, 5} : Finset (Fin 6)) := by
    have hn2 : k' c ≠ 2 := fun he => hkc2 (F.injective (he.trans hF2.symm))
    have hn3 : k' c ≠ 3 := fun he => hkc3 (F.injective (he.trans hF3.symm))
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases palette (k' c) with he | he | he | he | he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact (hn2 he).elim
    · exact (hn3 he).elim
    · exact (hkc4' he).elim
    · exact Or.inr (Or.inr he)
  obtain ⟨d, hd, hdout, hdh, hdb, hdc, hpathz, hpatht⟩ :=
    PaperFour.TransferReferencePaths.transfer_reference_paths G A B T R L p q z t u v c h
      C f g' k' hc hsep hcomp hnd hT.symm hhUV hRT hLT (fun a ha => (hC a ha).2)
      hdisj hCc' (fun a ha a' ha' e => hf a a' ha ha' e) hff hfU hfR hfL
      (fun a ha a' ha' e => renProper E g hg a a' ha ha' e)
      (fun a ha a' ha' e => renProper F k hk a a' ha ha' e)
      (renFixed E g hgf hE1 hE2 hE3) (renFixed F k hkf hF1 hF2 hF3)
      ((congrArg E hgh).trans hE2) hgb' hgc' ((congrArg F hkv).trans hF3) hku'' hkc'
      (fun he => (hgavoid b hbU).1 (E.injective (he.trans hE1.symm)))
      (fun he => he.elim
        (fun eg => (hgavoid c hcU).1 (E.injective (eg.trans hE1.symm)))
        (fun ek => (hkavoid c hcU).1 (F.injective (ek.trans hF1.symm))))
  have hrest (a : Fin G.n) (ha : a ∈ R ∪ L) : d a = f a :=
    hdout a
      (fun hb => (Finset.mem_sdiff.mp ((hC b hbU).2.2.1 hb)).2 ha)
      (fun hc' => (Finset.mem_sdiff.mp ((hC c hcU).2.2.1 hc')).2 ha)
  have hRP : P ⊆ R := by
    intro a ha
    rw [← hRT] at ha
    exact (Finset.mem_inter.mp ha).1
  have hLzt : ({z, t} : Finset (Fin G.n)) ⊆ L := by
    intro a ha
    rw [← hLT] at ha
    exact (Finset.mem_inter.mp ha).1
  have hdf : fixed d :=
    ⟨(hrest p (Finset.mem_union.mpr (Or.inl (hRP (by simp [P]))))).trans hff.1,
      (hrest q (Finset.mem_union.mpr (Or.inl (hRP (by simp [P]))))).trans hff.2.1,
      (hrest z (Finset.mem_union.mpr (Or.inr (hLzt (by simp))))).trans hff.2.2.1,
      (hrest t (Finset.mem_union.mpr (Or.inr (hLzt (by simp))))).trans hff.2.2.2⟩
  refine ⟨hhUV, d, (fun a a' ha ha' e => hd a ha a' ha' e), hdf, hrest, hdh, hdc,
    ?_, ?_, ?_⟩
  · intro a ha hah
    have hab : a = b := by
      by_cases he : h = u
      · rw [show b = v by simp [b, he]]
        exact Finset.mem_singleton.mp
          ((Finset.mem_insert.mp ha).resolve_left (fun hau => hah (hau.trans he.symm)))
      · rw [show b = u by simp [b, he]]
        have hhv := Finset.mem_singleton.mp ((Finset.mem_insert.mp hhUV).resolve_left he)
        rcases Finset.mem_insert.mp ha with hau | hav
        · exact hau
        · exact (hah ((Finset.mem_singleton.mp hav).trans hhv.symm)).elim
    exact hab ▸ hdb
  · exact hpathz.mono (fun a ha =>
      ⟨Finset.mem_sdiff.mpr ⟨ha.1, fun he => (Finset.mem_union.mp he).elim ha.2.1 ha.2.2.1⟩,
        ha.2.2.2⟩)
  · exact hpatht.mono (fun a ha =>
      ⟨Finset.mem_sdiff.mpr ⟨ha.1, fun he => (Finset.mem_union.mp he).elim ha.2.1 ha.2.2.1⟩,
        ha.2.2.2⟩)

end PaperFour.TransferJointReferenceFromActualExtremeMinors

#print axioms PaperFour.TransferJointReferenceFromActualExtremeMinors.transfer_joint_reference_from_actual_extreme_minors
