import PaperFour.OrderingOwnedSplitPrescription
import PaperFour.OrderingSafeOwnedSplitGlue
import PaperFour.WalkNodup

namespace PaperFour.OrderingExtremeSplitEndWitnesses
open C21 C21.Graph Finset
open scoped Classical
private theorem extreme_split_colour_permutation (i j k : Fin 6)
    (hji : j ≠ i) (hjk : j ≠ k) :
    ∃ π : Fin 6 ≃ Fin 6, π i = 1 ∧ π j = 2 ∧ (π k = 1 ∨ π k = 3) := by
  let s : Fin 6 ≃ Fin 6 := Equiv.swap i 1
  have hsi : s i = 1 := by simp [s]
  let r : Fin 6 ≃ Fin 6 := Equiv.swap (s j) 2
  have hn : (1 : Fin 6) ≠ s j := by
    intro h
    exact hji (s.injective (h.symm.trans hsi.symm))
  have hr : r 1 = 1 := Equiv.swap_apply_of_ne_of_ne hn (by decide)
  let σ := s.trans r
  have hi : σ i = 1 := by
    change r (s i) = 1
    rw [hsi, hr]
  have hj : σ j = 2 := by
    change r (s j) = 2
    simp [r]
  by_cases hki : k = i
  · exact ⟨σ, hi, hj, Or.inl (by rw [hki, hi])⟩
  · refine ⟨σ.trans (Equiv.swap (σ k) 3), ?_, ?_, Or.inr ?_⟩
    · change Equiv.swap (σ k) 3 (σ i) = 1
      rw [hi]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h
        exact hki (σ.injective (h.symm.trans hi.symm))
      · decide
    · change Equiv.swap (σ k) 3 (σ j) = 2
      rw [hj]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h
        exact hjk (σ.injective (hj.trans h))
      · decide
    · change Equiv.swap (σ k) 3 (σ k) = 3
      simp

private theorem extreme_split_normalized_prescription (G : Graph)
    (T A B U R L X Y : Finset (Fin G.n)) (p q z t : Fin G.n) :
    let D := A ∪ T
    let W : Finset (Fin G.n) := {p, q, z, t}
    let N := D \ (R ∪ L)
    let C := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w)
    let conn := fun (S : Finset (Fin G.n)) =>
      ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b
    let touch := fun (S S' : Finset (Fin G.n)) =>
      ∃ a ∈ S, ∃ b ∈ S', G.graph.Adj a b
    let proper := fun (E : Finset (Fin G.n)) (d : Fin G.n → Fin 6) =>
      ∀ a ∈ E ∪ T, ∀ b ∈ E ∪ T, G.graph.Adj a b → d a ≠ d b
    let fixed := fun (d : Fin G.n → Fin 6) =>
      d p = 1 ∧ d q = 1 ∧ d z = 2 ∧ (d t = 1 ∨ d t = 3)
    SevenColour.CriticalAt 6 G →
    G.Separated A B →
    (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) →
    A.Nonempty →
    [p, q, z, t].Nodup →
    T = U ∪ W →
    Disjoint U W →
    G.graph.IsIndepSet (↑U : Set (Fin G.n)) →
    ¬ G.graph.Adj p q →
    R ⊆ D →
    L ⊆ D \ R →
    R ∩ T = {p, q} →
    L ∩ T = {z, t} →
    conn R →
    X ∪ Y = L →
    Disjoint X Y →
    z ∈ X →
    t ∈ Y →
    conn X →
    conn Y →
    touch X Y →
    (G.graph.Adj z p ∨ G.graph.Adj z q) →
    ∃ g : Fin G.n → Fin 6, proper B g ∧ fixed g ∧
      ((G.graph.Adj t p ∨ G.graph.Adj t q) → g t = 3) ∧
      (∀ u ∈ U, ∀ v ∈ U, C u = C v → g u = g v) ∧
      (∀ u ∈ U,
        (g u = g p → ¬ touch (C u) R) ∧
        (g u = g z → ¬ touch (C u) X) ∧
        (g u = g t → ¬ touch (C u) Y)) ∧
      (U.image g \ W.image g).card ≤ (U.image C).card := by
  classical
  intro D W N C conn touch proper fixed
  intro hcrit hsep hT hA hnodup hUW hdis hind hpq hR hL hRT hLT hconnR
  intro hXY hdisXY hzX htY hconnX hconnY htouch hzadj
  obtain ⟨c, hc, hcpq, hczp, hczt, hctadj, hcconst, hccontact⟩ :=
    PaperFour.OrderingOwnedSplitPrescription.ordering_owned_split_prescription
      G T A B U R L X Y p q z t hcrit hsep hT hA hnodup hUW hdis hind hpq
      hR hL hRT hLT hconnR hXY hdisXY hzX htY hconnX hconnY htouch hzadj
  obtain ⟨π, hπp, hπz, hπt⟩ :=
    extreme_split_colour_permutation (c p) (c z) (c t) hczp hczt
  let g : Fin G.n → Fin 6 := fun w => π (c w)
  have hgEq (a b : Fin G.n) : g a = g b ↔ c a = c b :=
    ⟨fun h => π.injective h, fun h => congrArg (fun x => π x) h⟩
  have hconst : ∀ u ∈ U, ∀ v ∈ U, C u = C v → g u = g v := by
    intro u hu v hv huv
    exact (hgEq u v).2 (hcconst u hu v hv huv)
  refine ⟨g, ?_, ?_, ?_, hconst, ?_, ?_⟩
  · intro a ha b hb hab he
    exact hc a ha b hb hab ((hgEq a b).1 he)
  · exact ⟨hπp, ((hgEq p q).2 hcpq).symm.trans hπp, hπz, hπt⟩
  · intro htadj
    rcases hπt with ht | ht
    · have htp : g t = g p := ht.trans hπp.symm
      exact (hctadj htadj ((hgEq t p).1 htp)).elim
    · exact ht
  · intro u hu
    obtain ⟨hup, huz, hut⟩ := hccontact u hu
    exact ⟨fun h => hup ((hgEq u p).1 h),
      fun h => huz ((hgEq u z).1 h), fun h => hut ((hgEq u t).1 h)⟩
  · let e : Finset (Fin G.n) → Fin 6 := fun S =>
      if h : ∃ u, u ∈ U ∧ C u = S then g (Classical.choose h) else 0
    have he (u : Fin G.n) (hu : u ∈ U) : e (C u) = g u := by
      have h : ∃ v, v ∈ U ∧ C v = C u := ⟨u, hu, rfl⟩
      change (if h' : ∃ v, v ∈ U ∧ C v = C u
        then g (Classical.choose h') else 0) = g u
      rw [dif_pos h]
      exact hconst _ (Classical.choose_spec h).1 u hu (Classical.choose_spec h).2
    calc
      (U.image g \ W.image g).card ≤ (U.image g).card :=
        Finset.card_le_card fun _ ha => (Finset.mem_sdiff.mp ha).1
      _ ≤ ((U.image C).image e).card := by
        apply Finset.card_le_card
        intro a ha
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_image.mpr
          ⟨C u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, he u hu⟩
      _ ≤ (U.image C).card := Finset.card_image_le
private theorem extreme_split_walk_support_ends {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {a b : V} (l : H.Walk a b) :
    a ∈ l.support.toFinset ∧ b ∈ l.support.toFinset := by
  induction l with
  | nil => simp [SimpleGraph.Walk.support]
  | @cons a m b ham l ih =>
    have hb : b ∈ l.support := List.mem_toFinset.mp ih.2
    exact ⟨by simp [SimpleGraph.Walk.support],
      by simp [SimpleGraph.Walk.support, hb]⟩

private theorem extreme_split_walk_from_head {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {a b : V} (l : H.Walk a b) :
    ∀ w ∈ l.support.toFinset,
      Within H (fun x => x ∈ l.support.toFinset) a w := by
  induction l with
  | @nil a =>
    intro w hw
    have he : w = a := by simpa [SimpleGraph.Walk.support] using hw
    subst w
    exact Within.refl hw
  | @cons a m b ham l ih =>
    have hs (x : V) :
        x ∈ (SimpleGraph.Walk.cons ham l).support.toFinset ↔
          x = a ∨ x ∈ l.support.toFinset := by
      simp [SimpleGraph.Walk.support]
    have ha' := (hs a).2 (Or.inl rfl)
    intro w hw
    rcases (hs w).1 hw with he | hw'
    · subst w
      exact Within.refl ha'
    · have hm' := (hs m).2 (Or.inr (extreme_split_walk_support_ends l).1)
      exact (Within.step (Within.refl ha') ham hm').trans
        ((ih w hw').mono (fun x hx => (hs x).2 (Or.inr hx)))

private theorem extreme_split_walk_first {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {a b : V} (l : H.Walk a b)
    (hn : l.support.Nodup) (hab : a ≠ b) :
    let L := l.support.toFinset
    ({a} : Finset V) ∪ L.erase a = L ∧
      Disjoint ({a} : Finset V) (L.erase a) ∧ b ∈ L.erase a ∧
      (∀ x ∈ L.erase a, ∀ y ∈ L.erase a,
        Within H (fun w => w ∈ L.erase a) x y) ∧
      ∃ x ∈ L.erase a, H.Adj a x := by
  cases l with
  | nil => exact (hab rfl).elim
  | @cons a m b ham l =>
    change (a :: l.support).Nodup at hn
    have hnot : a ∉ l.support.toFinset := by
      simpa only [List.mem_toFinset] using (List.nodup_cons.mp hn).1
    have hfull : (SimpleGraph.Walk.cons ham l).support.toFinset =
        insert a l.support.toFinset := by
      ext w
      simp [SimpleGraph.Walk.support]
    have herase : (insert a l.support.toFinset).erase a = l.support.toFinset := by
      ext w
      by_cases hw : w = a
      · subst w
        simp [hnot]
      · simp [hw]
    dsimp only
    rw [hfull, herase]
    obtain ⟨hm, hb⟩ := extreme_split_walk_support_ends l
    refine ⟨?_, ?_, hb, ?_, m, hm, ham⟩
    · ext w
      simp
    · apply Finset.disjoint_left.mpr
      intro w hw hwl
      exact hnot ((Finset.mem_singleton.mp hw) ▸ hwl)
    · intro x hx y hy
      exact (extreme_split_walk_from_head l x hx).reverse.trans
        (extreme_split_walk_from_head l y hy)

private theorem extreme_split_walk_end_partitions {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {a b : V} (l : H.Walk a b)
    (hl : l.IsPath) (hab : a ≠ b) :
    let L := l.support.toFinset
    let conn := fun (S : Finset V) =>
      ∀ x ∈ S, ∀ y ∈ S, Within H (fun w => w ∈ S) x y
    let touch := fun (X Y : Finset V) => ∃ x ∈ X, ∃ y ∈ Y, H.Adj x y
    let split := fun (X Y : Finset V) =>
      X ∪ Y = L ∧ Disjoint X Y ∧ a ∈ X ∧ b ∈ Y ∧ conn X ∧ conn Y ∧ touch X Y
    split {a} (L.erase a) ∧ split (L.erase b) {b} := by
  intro L conn touch split
  have hn : l.support.Nodup := by
    first
    | exact hl
    | exact hl.support_nodup
    | exact hl.nodup_support
    | simpa [SimpleGraph.Walk.IsPath] using hl
  have hrev : l.reverse.support = l.support.reverse := by
    first
    | exact SimpleGraph.Walk.support_reverse l
    | simp
  have hnr : l.reverse.support.Nodup := by
    rw [hrev]
    first
    | exact hn.reverse
    | simpa using hn
  have hL : l.reverse.support.toFinset = L := by
    change l.reverse.support.toFinset = l.support.toFinset
    ext w
    simp [hrev]
  have hsingle (w : V) : conn {w} := by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    exact Within.refl (Finset.mem_singleton_self w)
  obtain ⟨hXY, hdis, hb, hconn, x, hx, hax⟩ :=
    extreme_split_walk_first l hn hab
  obtain ⟨hYX', hdis', ha', hconn', y, hy, hby⟩ :=
    extreme_split_walk_first l.reverse hnr hab.symm
  rw [hL] at hYX' hdis' ha' hconn' hy
  refine ⟨⟨hXY, hdis, by simp, hb, hsingle a, hconn, ?_⟩,
    ⟨?_, hdis'.symm, ha', by simp, hconn', hsingle b, ?_⟩⟩
  · exact ⟨a, by simp, x, hx, hax⟩
  · simpa only [Finset.union_comm] using hYX'
  · exact ⟨y, hy, b, by simp, hby.symm⟩
private theorem extreme_split_no_merged_match (G : Graph)
    (T U B : Finset (Fin G.n)) (p q z t : Fin G.n)
    (hT : T = U ∪ {p, q, z, t}) (hdis : Disjoint U {p, q, z, t})
    (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    (hbound : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (d : Fin G.n → Fin 6)
    (hd : ∀ a ∈ B ∪ T, ∀ b ∈ B ∪ T, G.graph.Adj a b → d a ≠ d b)
    (hdp : d p = 1) (hdq : d q = 1) (hdt : d t = 1)
    {u : Fin G.n} (hu : u ∈ U) (hdu : d u = 1) : False := by
  classical
  have haway (w : Fin G.n) (hw : w ∈ ({p, q, z, t} : Finset (Fin G.n))) :
      u ≠ w := by
    intro he
    exact Finset.disjoint_left.mp hdis hu (he.symm ▸ hw)
  have hup : u ≠ p := haway p (by simp)
  have huq : u ≠ q := haway q (by simp)
  have hut : u ≠ t := haway t (by simp)
  let I : Finset (Fin G.n) := {u, p, q, t}
  have hIT : I ⊆ T := by
    intro a ha
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h | h
    · exact h.symm ▸ (hT.symm ▸ Finset.mem_union.mpr (Or.inl hu))
    · rw [h, hT]
      exact Finset.mem_union.mpr (Or.inr (by simp))
    · rw [h, hT]
      exact Finset.mem_union.mpr (Or.inr (by simp))
    · rw [h, hT]
      exact Finset.mem_union.mpr (Or.inr (by simp))
  have hmono (a : Fin G.n) (ha : a ∈ I) : d a = 1 := by
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h | h
    · exact h.symm ▸ hdu
    · exact h.symm ▸ hdp
    · exact h.symm ▸ hdq
    · exact h.symm ▸ hdt
  have hind : G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
    intro a ha b hb _ hab
    exact hd a (Finset.mem_union.mpr (Or.inr (hIT ha)))
      b (Finset.mem_union.mpr (Or.inr (hIT hb))) hab
      ((hmono a ha).trans (hmono b hb).symm)
  have hc : I.card = 4 := by
    first
    | simp [I, Finset.card_insert_of_notMem, hup, huq, hut, hpq, hpt, hqt]
    | have hn : [u, p, q, t].Nodup := by simp [hup, huq, hut, hpq, hpt, hqt]
      simpa [I] using List.toFinset_card_of_nodup hn
  have hle := hbound I hIT hind
  omega

private theorem extreme_split_end_prescriptions (G : Graph)
    (T A B U R : Finset (Fin G.n)) (p q z t : Fin G.n)
    (l : G.graph.Walk z t) (f : Fin G.n → Fin 6) :
    let D := A ∪ T
    let W : Finset (Fin G.n) := {p, q, z, t}
    let L := l.support.toFinset
    let N := D \ (R ∪ L)
    let C := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w)
    let conn := fun (S : Finset (Fin G.n)) =>
      ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b
    let touch := fun (S S' : Finset (Fin G.n)) =>
      ∃ a ∈ S, ∃ b ∈ S', G.graph.Adj a b
    let proper := fun (E : Finset (Fin G.n)) (d : Fin G.n → Fin 6) =>
      ∀ a ∈ E ∪ T, ∀ b ∈ E ∪ T, G.graph.Adj a b → d a ≠ d b
    let fixed := fun (d : Fin G.n → Fin 6) =>
      d p = 1 ∧ d q = 1 ∧ d z = 2 ∧ (d t = 1 ∨ d t = 3)
    let ready := fun (d : Fin G.n → Fin 6) =>
      proper B d ∧ fixed d ∧
      (∀ u ∈ U, ∀ v ∈ U, C u = C v → d u = d v) ∧
      (U.image d \ W.image d).card ≤ (U.image C).card ∧
      (∀ u ∈ U, d u = 1 → d t = 3 ∧ ¬ touch (C u) R)
    SevenColour.CriticalAt 6 G →
    G.Separated A B →
    (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) →
    A.Nonempty →
    [p, q, z, t].Nodup →
    T = U ∪ W →
    Disjoint U W →
    (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) →
    l.IsPath →
    R ⊆ D →
    L ⊆ D \ R →
    R ∩ T = {p, q} →
    L ∩ T = {z, t} →
    conn R →
    (G.graph.Adj z p ∨ G.graph.Adj z q) →
    proper A f →
    (∀ u ∈ U, f u = 0) →
    f p = 1 → f q = 1 → f z = 2 → f t = 3 →
    ∃ g k : Fin G.n → Fin 6, ready g ∧ ready k ∧
      (∀ u ∈ U, g u = 2 → ¬ touch (C u) {z}) ∧
      (∀ u ∈ U, g t = 3 → g u = 3 → ¬ touch (C u) (L.filter fun w => f w = 3)) ∧
      (∀ u ∈ U, k u = 2 → ¬ touch (C u) (L.filter fun w => f w = 2)) ∧
      (∀ u ∈ U, k t = 3 → k u = 3 → ¬ touch (C u) {t}) := by
  classical
  intro D W L N C conn touch proper fixed ready
  intro hcrit hsep hout hA hn hT hdis hbound hpath hR hL hRT hLT hconnR hzadj
  intro hf hfU hfp hfq hfz hft
  have hne : p ≠ q ∧ p ≠ t ∧ q ≠ t ∧ z ≠ t := by
    simp at hn
    tauto
  obtain ⟨hpq, hpt, hqt, hzt⟩ := hne
  have hUT : U ⊆ T := by
    intro u hu
    rw [hT]
    exact Finset.mem_union.mpr (Or.inl hu)
  have hpin : p ∈ A ∪ T := by rw [hT]; simp [W]
  have hqin : q ∈ A ∪ T := by rw [hT]; simp [W]
  have hpqadj : ¬ G.graph.Adj p q := fun he =>
    hf p hpin q hqin he (hfp.trans hfq.symm)
  have hind : G.graph.IsIndepSet (↑U : Set (Fin G.n)) := by
    intro a ha b hb _ hab
    exact hf a (Finset.mem_union.mpr (Or.inr (hUT ha)))
      b (Finset.mem_union.mpr (Or.inr (hUT hb))) hab
      ((hfU a ha).trans (hfU b hb).symm)
  have get (X Y : Finset (Fin G.n)) (hXY : X ∪ Y = L) (hdXY : Disjoint X Y)
      (hzX : z ∈ X) (htY : t ∈ Y) (hX : conn X) (hY : conn Y)
      (hXYadj : touch X Y) :
      ∃ d, ready d ∧
        (∀ u ∈ U, (d u = 2 → ¬ touch (C u) X) ∧
          (d u = d t → ¬ touch (C u) Y)) := by
    obtain ⟨d, hd, hfix, _, hconst, howned, hcard⟩ :=
      extreme_split_normalized_prescription G T A B U R L X Y p q z t
        hcrit hsep hout hA hn hT hdis hind hpqadj hR hL hRT hLT hconnR
        hXY hdXY hzX htY hX hY hXYadj hzadj
    obtain ⟨hdp, hdq, hdz, hdt⟩ := hfix
    refine ⟨d, ⟨hd, ⟨hdp, hdq, hdz, hdt⟩, hconst, hcard, ?_⟩, ?_⟩
    · intro u hu hu1
      have ht3 : d t = 3 := by
        rcases hdt with ht | ht
        · exact (extreme_split_no_merged_match G T U B p q z t hT hdis
            hpq hpt hqt hbound d hd hdp hdq ht hu hu1).elim
        · exact ht
      exact ⟨ht3, (howned u hu).1 (hu1.trans hdp.symm)⟩
    · intro u hu
      exact ⟨fun hu2 => (howned u hu).2.1 (hu2.trans hdz.symm), (howned u hu).2.2⟩
  obtain ⟨⟨he, hde, hze, hte, hXe, hYe, hae⟩, ⟨hl, hdl, hzl, htl, hXl, hYl, hal⟩⟩ :=
    extreme_split_walk_end_partitions l hpath hzt
  obtain ⟨g, hg, hge⟩ := get {z} (L.erase z) he hde hze hte hXe hYe hae
  obtain ⟨k, hk, hkl⟩ := get (L.erase t) {t} hl hdl hzl htl hXl hYl hal
  refine ⟨g, k, hg, hk, fun u hu => (hge u hu).1, ?_, ?_, ?_⟩
  · rintro u hu ht hu3 ⟨a, ha, b, hb, hab⟩
    obtain ⟨hbL, hbf⟩ := Finset.mem_filter.mp hb
    have hbz : b ≠ z := by
      intro h
      rw [h, hfz] at hbf
      exact (by decide : (2 : Fin 6) ≠ 3) hbf
    exact (hge u hu).2 (hu3.trans ht.symm)
      ⟨a, ha, b, Finset.mem_erase.mpr ⟨hbz, hbL⟩, hab⟩
  · rintro u hu hu2 ⟨a, ha, b, hb, hab⟩
    obtain ⟨hbL, hbf⟩ := Finset.mem_filter.mp hb
    have hbt : b ≠ t := by
      intro h
      rw [h, hft] at hbf
      exact (by decide : (3 : Fin 6) ≠ 2) hbf
    exact (hkl u hu).1 hu2
      ⟨a, ha, b, Finset.mem_erase.mpr ⟨hbt, hbL⟩, hab⟩
  · intro u hu ht hu3
    exact (hkl u hu).2 (hu3.trans ht.symm)
private theorem extreme_split_no_matching_partition (G : Graph)
    (T A B : Finset (Fin G.n))
    (hcrit : SevenColour.CriticalAt 6 G) (hsep : G.Separated A B)
    (hout : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (g : Fin G.n → Fin 6)
    (hg : ∀ a ∈ B ∪ T, ∀ b ∈ B ∪ T, G.graph.Adj a b → g a ≠ g b) :
    ¬ ∃ d : Fin G.n → Fin 6,
      (∀ a ∈ A ∪ T, ∀ b ∈ A ∪ T, G.graph.Adj a b → d a ≠ d b) ∧
      ∀ a ∈ T, ∀ b ∈ T, d a = d b ↔ g a = g b := by
  classical
  rintro ⟨d, hd, hmatch⟩
  let X : Set (Fin G.n) := ↑(A ∪ T)
  let Y : Set (Fin G.n) := ↑(B ∪ T)
  have hcover : X ∪ Y = Set.univ := by
    ext w
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    change w ∈ A ∪ T ∨ w ∈ B ∪ T
    by_cases ha : w ∈ A
    · exact Or.inl (Finset.mem_union.mpr (Or.inl ha))
    by_cases hb : w ∈ B
    · exact Or.inr (Finset.mem_union.mpr (Or.inl hb))
    · exact Or.inl (Finset.mem_union.mpr (Or.inr ((hout w).2 ⟨ha, hb⟩)))
  have hcross : ∀ a ∉ Y, ∀ b ∉ X, ¬ G.graph.Adj a b := by
    intro a ha b hb
    have hat : a ∉ T := fun h => ha (Finset.mem_union.mpr (Or.inr h))
    have hbt : b ∉ T := fun h => hb (Finset.mem_union.mpr (Or.inr h))
    have haA : a ∈ A := by
      by_contra h
      exact hat ((hout a).2 ⟨h, fun haB => ha (Finset.mem_union.mpr (Or.inl haB))⟩)
    have hbB : b ∈ B := by
      by_contra h
      exact hbt ((hout b).2 ⟨fun hbA => hb (Finset.mem_union.mpr (Or.inl hbA)), h⟩)
    exact hsep.2 a haA b hbB
  have hinter (w : ↑(X ∩ Y)) : w.1 ∈ T := by
    have hx : w.1 ∈ A ∪ T := w.2.1
    have hy : w.1 ∈ B ∪ T := w.2.2
    rcases Finset.mem_union.mp hx with ha | ht
    · rcases Finset.mem_union.mp hy with hb | ht
      · exact (Finset.disjoint_left.mp hsep.1 ha hb).elim
      · exact ht
    · exact ht
  let cX : (SimpleGraph.induce X G.graph).Coloring (Fin 6) :=
    SimpleGraph.Coloring.mk (fun a => d a.1) (by
      intro a b hab
      exact hd a.1 a.2 b.1 b.2 hab)
  let cY : (SimpleGraph.induce Y G.graph).Coloring (Fin 6) :=
    SimpleGraph.Coloring.mk (fun a => g a.1) (by
      intro a b hab
      exact hg a.1 a.2 b.1 b.2 hab)
  have hcol : G.graph.Colorable 6 := by
    refine Paper2.ExtMader.colour_of_matching_partitions hcover hcross cX cY ?_
    intro a b
    change d a.1 = d b.1 ↔ g a.1 = g b.1
    exact hmatch a.1 (hinter a) b.1 (hinter b)
  first
  | exact hcrit.1 hcol
  | exact hcrit.not_colorable hcol
  | exact hcrit.notColorable hcol
  | have hn : ¬ G.graph.Colorable 6 := by exact?
    exact hn hcol

private theorem extreme_split_fresh_le_two (G : Graph)
    (T A B U W : Finset (Fin G.n)) (m : ℕ)
    (hcrit : SevenColour.CriticalAt 6 G) (hsep : G.Separated A B)
    (hout : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) :
    let proper := fun (E : Finset (Fin G.n)) (d : Fin G.n → Fin 6) =>
      ∀ a ∈ E ∪ T, ∀ b ∈ E ∪ T, G.graph.Adj a b → d a ≠ d b
    ∀ (fixed : (Fin G.n → Fin 6) → Prop),
      (m ≤ 2 ∨ ∀ g, proper B g → fixed g → 3 ≤ (U.image g \ W.image g).card →
        ∃ d, proper A d ∧ ∀ a ∈ T, ∀ b ∈ T, d a = d b ↔ g a = g b) →
      ∀ g, proper B g → fixed g → (U.image g \ W.image g).card ≤ m →
        (U.image g \ W.image g).card ≤ 2 := by
  intro proper fixed halt g hg hfix hcap
  rcases halt with hm | hlarge
  · exact hcap.trans hm
  · by_contra h
    have hthree : 3 ≤ (U.image g \ W.image g).card := by omega
    exact extreme_split_no_matching_partition G T A B hcrit hsep hout g hg
      (hlarge g hg hfix hthree)
private theorem extreme_split_transport {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (D U W N : Finset V) (f g : V → Fin 6)
    (hU : U ⊆ N) (hW : W ⊆ D) (hWN : Disjoint W N)
    (hf : ∀ a ∈ D, ∀ b ∈ D, H.Adj a b → f a ≠ f b)
    (hfU : ∀ u ∈ U, f u = 0) (hfW : ∀ w ∈ W, f w = g w)
    (havoid : ∀ b ∈ D, b ∉ N → f b ≠ 0 ∧ f b ≠ 5)
    (hsmall : (U.image g \ W.image g).card ≤ 2) :
    let C := fun u => N.filter (fun w => Within H (fun x => x ∈ N) u w)
    (∀ u ∈ U, ∀ v ∈ U, C u = C v → g u = g v) →
    (∀ u ∈ U, g u ∈ W.image g → ∀ a ∈ C u, ∀ b ∈ D,
      b ∉ N → H.Adj a b → f b ≠ g u) →
    ∃ d : V → Fin 6, (∀ a ∈ D, ∀ b ∈ D, H.Adj a b → d a ≠ d b) ∧
      ∀ a ∈ U ∪ W, ∀ b ∈ U ∪ W, d a = d b ↔ g a = g b := by
  classical
  intro C hconst hsafe
  let F := U.image g \ W.image g
  let j := Fintype.equivFin ↥F
  let code (i : Fin 6) : Fin 6 :=
    if hi : i ∈ F then if (j ⟨i, hi⟩).val = 0 then 0 else 5 else i
  have hF : Fintype.card ↥F ≤ 2 := by
    rw [Fintype.card_coe]
    exact hsmall
  have hfix (i : Fin 6) (hi : i ∉ F) : code i = i := by simp [code, hi]
  have hfresh (i : Fin 6) (hi : i ∈ F) : code i = 0 ∨ code i = 5 := by
    by_cases h : (j ⟨i, hi⟩).val = 0 <;> simp [code, hi, h]
  have hfinj (i k : Fin 6) (hi : i ∈ F) (hk : k ∈ F)
      (he : code i = code k) : i = k := by
    have hvi := (j ⟨i, hi⟩).isLt
    have hvk := (j ⟨k, hk⟩).isLt
    have hv : (j ⟨i, hi⟩).val = (j ⟨k, hk⟩).val := by
      by_cases hi0 : (j ⟨i, hi⟩).val = 0 <;>
        by_cases hk0 : (j ⟨k, hk⟩).val = 0 <;>
        simp [code, hi, hk, hi0, hk0] at he <;> omega
    exact congrArg Subtype.val (j.injective (Fin.ext hv))
  have hWnot (i : Fin 6) (hi : i ∈ W.image g) : i ∉ F :=
    fun h => (Finset.mem_sdiff.mp h).2 hi
  have hWavoid (i : Fin 6) (hi : i ∈ W.image g) : i ≠ 0 ∧ i ≠ 5 := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hi
    rw [← hfW w hw]
    exact havoid w (hW hw) (Finset.disjoint_left.mp hWN hw)
  have hmix (i k : Fin 6) (hi : i ∈ F) (hk : k ∈ W.image g) :
      code i ≠ code k := by
    rw [hfix k (hWnot k hk)]
    rcases hfresh i hi with h | h
    · rw [h]
      exact (hWavoid k hk).1.symm
    · rw [h]
      exact (hWavoid k hk).2.symm
  have hused (a : V) (ha : a ∈ U ∪ W) : g a ∈ F ∨ g a ∈ W.image g := by
    by_cases h : g a ∈ W.image g
    · exact Or.inr h
    · rcases Finset.mem_union.mp ha with hu | hw
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨a, hu, rfl⟩, h⟩)
      · exact (h (Finset.mem_image.mpr ⟨a, hw, rfl⟩)).elim
  have hinj (a : V) (ha : a ∈ U ∪ W) (b : V) (hb : b ∈ U ∪ W)
      (he : code (g a) = code (g b)) : g a = g b := by
    rcases hused a ha with ha' | ha' <;> rcases hused b hb with hb' | hb'
    · exact hfinj _ _ ha' hb' he
    · exact (hmix _ _ ha' hb' he).elim
    · exact (hmix _ _ hb' ha' he.symm).elim
    · rwa [hfix _ (hWnot _ ha'), hfix _ (hWnot _ hb')] at he
  let P := fun a => ∃ u ∈ U, Within H (fun x => x ∈ N) u a
  let r (a : V) : Fin 6 := if h : P a then code (g (Classical.choose h)) else 0
  let d (a : V) : Fin 6 := Equiv.swap 0 (r a) (f a)
  have hr (u : V) (hu : u ∈ U) (a : V) (hua : Within H (fun x => x ∈ N) u a) :
      r a = code (g u) := by
    have h : P a := ⟨u, hu, hua⟩
    have hv := Classical.choose_spec h
    have hC : C (Classical.choose h) = C u := by
      ext w
      simp only [C, Finset.mem_filter]
      exact ⟨fun ⟨hw, hp⟩ => ⟨hw, (hua.trans hv.2.reverse).trans hp⟩,
        fun ⟨hw, hp⟩ => ⟨hw, (hv.2.trans hua.reverse).trans hp⟩⟩
    simpa only [r, dite_eq_left h] using congrArg code (hconst _ hv.1 u hu hC)
  have hdoff (a : V) (ha : a ∉ N) : d a = f a := by
    have hn : ¬ P a := fun ⟨u, _, h⟩ => ha h.finish
    simp [d, r, hn]
  have hcross (a : V) (ha : a ∈ D) (b : V) (hb : b ∈ D) (hbn : b ∉ N)
      (hab : H.Adj a b) : d a ≠ d b := by
    by_cases hp : P a
    · obtain ⟨u, hu, hua⟩ := hp
      have hno : f b ≠ code (g u) := by
        by_cases hF' : g u ∈ F
        · rcases hfresh _ hF' with h | h
          · rw [h]
            exact (havoid b hb hbn).1
          · rw [h]
            exact (havoid b hb hbn).2
        · have hw : g u ∈ W.image g := by
            by_contra hn
            exact hF' (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨u, hu, rfl⟩, hn⟩)
          rw [hfix _ hF']
          exact hsafe u hu hw a (Finset.mem_filter.mpr ⟨hua.finish, hua⟩) b hb hbn hab
      have heq : Equiv.swap 0 (r a) (f b) = f b :=
        Equiv.swap_apply_of_ne_of_ne (havoid b hb hbn).1 (by rwa [hr u hu a hua])
      intro he
      apply hf a ha b hb hab
      apply (Equiv.swap 0 (r a)).injective
      exact (he.trans (hdoff b hbn)).trans heq.symm
    · have hda : d a = f a := by simp [d, r, hp]
      rw [hda, hdoff b hbn]
      exact hf a ha b hb hab
  refine ⟨d, ?_, ?_⟩
  · intro a ha b hb hab
    by_cases hbn : b ∈ N
    · by_cases han : a ∈ N
      · have hrab : r a = r b := by
          by_cases hp : P a
          · obtain ⟨u, hu, hua⟩ := hp
            exact (hr u hu a hua).trans (hr u hu b (hua.step hab hbn)).symm
          · have hpb : ¬ P b := fun ⟨u, hu, hub⟩ =>
              hp ⟨u, hu, hub.step hab.symm han⟩
            simp [r, hp, hpb]
        intro he
        change Equiv.swap 0 (r a) (f a) = Equiv.swap 0 (r b) (f b) at he
        rw [← hrab] at he
        exact hf a ha b hb hab ((Equiv.swap 0 (r a)).injective he)
      · exact (hcross b hb a ha han hab.symm).symm
    · exact hcross a ha b hb hbn hab
  · have hon (a : V) (ha : a ∈ U ∪ W) : d a = code (g a) := by
      rcases Finset.mem_union.mp ha with hu | hw
      · simp [d, hfU a hu, hr a hu a (Within.refl (hU hu))]
      · rw [hdoff a (Finset.disjoint_left.mp hWN hw), hfW a hw,
          hfix _ (hWnot _ (Finset.mem_image.mpr ⟨a, hw, rfl⟩))]
    intro a ha b hb
    rw [hon a ha, hon b hb]
    exact ⟨hinj a ha b hb, congrArg code⟩
theorem ordering_extreme_split_end_witnesses : ∀ (G : Graph) (T A B U R : Finset (Fin G.n)) (p q z t : Fin G.n) (l : G.graph.Walk z t) (f : Fin G.n → Fin 6), let D := A ∪ T; let W := ({p,q,z,t} : Finset (Fin G.n)); let L := l.support.toFinset; let N := D \ (R ∪ L); let C := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w); let proper := fun (E : Finset (Fin G.n)) (d : Fin G.n → Fin 6) => ∀ a ∈ E ∪ T, ∀ b ∈ E ∪ T, G.graph.Adj a b → d a ≠ d b; let fixed := fun (g : Fin G.n → Fin 6) => g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ (g t = 1 ∨ g t = 3); SevenColour.CriticalAt 6 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → [p,q,z,t].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → l.IsPath → R ⊆ D → L ⊆ D \ R → R ∩ T = {p,q} → L ∩ T = {z,t} → (∀ a ∈ R, ∀ b ∈ R, Within G.graph (fun w => w ∈ R) a b) → (G.graph.Adj z p ∨ G.graph.Adj z q) → proper A f → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 3 → (∀ w ∈ R, f w = 1 ∨ f w = 4) → (∀ w ∈ L, f w = 2 ∨ f w = 3) → ((G.graph.Adj t p ∨ G.graph.Adj t q) ∨ ∃ e, proper A e ∧ e p = 1 ∧ e q = 1 ∧ e t = 1 ∧ (∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w))) → ((U.image C).card ≤ 2 ∨ ∀ g, proper B g → fixed g → 3 ≤ (U.image g \ W.image g).card → ∃ d, proper A d ∧ ∀ a ∈ T, ∀ b ∈ T, d a = d b ↔ g a = g b) → ∃ (g k : Fin G.n → Fin 6) (u v : Fin G.n), proper B g ∧ proper B k ∧ fixed g ∧ fixed k ∧ u ∈ U ∧ v ∈ U ∧ g u = 2 ∧ k v = 3 ∧ k t = 3 ∧ (∃ a ∈ C u, ∃ b ∈ L.erase z, f b = 2 ∧ G.graph.Adj a b) ∧ (∃ a ∈ C v, ∃ b ∈ L.erase t, f b = 3 ∧ G.graph.Adj a b) := by
  classical
  intro G T A B U R p q z t l f D W L N C proper fixed
  intro hcrit hsep hout hA hn hT hdis _ hbound hpath hR hL hRT hLT hconn hzadj
  intro hf hfU hfp hfq hfz hft hfR hfL hmerge halt
  let touch := fun (S S' : Finset (Fin G.n)) => ∃ a ∈ S, ∃ b ∈ S', G.graph.Adj a b
  have hUT : U ⊆ T := by
    rw [hT]
    exact fun _ h => Finset.mem_union.mpr (Or.inl h)
  have hWT : W ⊆ T := by
    rw [hT]
    exact fun _ h => Finset.mem_union.mpr (Or.inr h)
  have hWD : W ⊆ D := fun _ h => Finset.mem_union.mpr (Or.inr (hWT h))
  have hUD : U ⊆ D := fun _ h => Finset.mem_union.mpr (Or.inr (hUT h))
  have hUN : U ⊆ N := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨hUD hu, ?_⟩
    intro h
    apply Finset.disjoint_left.mp hdis hu
    rcases Finset.mem_union.mp h with hr | hl
    · have hm : u ∈ ({p, q} : Finset (Fin G.n)) := by
        rw [← hRT]
        exact Finset.mem_inter.mpr ⟨hr, hUT hu⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with he | he <;> simp [W, he]
    · have hm : u ∈ ({z, t} : Finset (Fin G.n)) := by
        rw [← hLT]
        exact Finset.mem_inter.mpr ⟨hl, hUT hu⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with he | he <;> simp [W, he]
  have hWN : Disjoint W N := by
    apply Finset.disjoint_left.mpr
    intro w hw hwn
    apply (Finset.mem_sdiff.mp hwn).2
    have hwr (h : w ∈ ({p, q} : Finset (Fin G.n))) : w ∈ R ∪ L := by
      rw [← hRT] at h
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp h).1)
    have hwl (h : w ∈ ({z, t} : Finset (Fin G.n))) : w ∈ R ∪ L := by
      rw [← hLT] at h
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp h).1)
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h | h | h
    · exact hwr (by simp [h])
    · exact hwr (by simp [h])
    · exact hwl (by simp [h])
    · exact hwl (by simp [h])
  have hRL (b : Fin G.n) (hb : b ∈ D) (hbn : b ∉ N) : b ∈ R ∨ b ∈ L := by
    by_contra h
    exact hbn (Finset.mem_sdiff.mpr ⟨hb, fun hm => h (Finset.mem_union.mp hm)⟩)
  have impossible (s : Fin G.n → Fin 6) (hs : proper B s) (hsfix : fixed s)
      (hconst : ∀ u ∈ U, ∀ v ∈ U, C u = C v → s u = s v)
      (hcap : (U.image s \ W.image s).card ≤ (U.image C).card)
      (h1 : ∀ u ∈ U, s u = 1 → s t = 3 ∧ ¬ touch (C u) R)
      (h2 : ∀ u ∈ U, s u = 2 → ¬ touch (C u) (L.filter fun w => f w = 2))
      (h3 : ∀ u ∈ U, s t = 3 → s u = 3 → ¬ touch (C u) (L.filter fun w => f w = 3)) :
      False := by
    have hsmall := extreme_split_fresh_le_two G T A B U W (U.image C).card
      hcrit hsep hout fixed halt s hs hsfix hcap
    obtain ⟨hp, hq, hz, ht⟩ := hsfix
    obtain ⟨e, he, hep, heq, het, hchange, hplain⟩ :
        ∃ e : Fin G.n → Fin 6, proper A e ∧ e p = 1 ∧ e q = 1 ∧ e t = s t ∧
          (∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w)) ∧
          (s t = 3 → e = f) := by
      rcases ht with ht1 | ht3
      · rcases hmerge with hadj | ⟨e, he, hep, heq, het, hchange⟩
        · have hmem (w : Fin G.n) (hw : w ∈ W) : w ∈ B ∪ T :=
            Finset.mem_union.mpr (Or.inr (hWT hw))
          have htm := hmem t (by simp [W])
          rcases hadj with h | h
          · exact (hs t htm p (hmem p (by simp [W])) h (ht1.trans hp.symm)).elim
          · exact (hs t htm q (hmem q (by simp [W])) h (ht1.trans hq.symm)).elim
        · exact ⟨e, he, hep, heq, het.trans ht1.symm, hchange,
            fun h => ((by decide : (1 : Fin 6) ≠ 3) (ht1.symm.trans h)).elim⟩
      · exact ⟨f, hf, hfp, hfq, hft.trans ht3.symm, fun _ _ => Or.inl rfl, fun _ => rfl⟩
    have hkeep (b : Fin G.n) (hb : b ∈ D) (i : Fin 6) (hi : i ≠ 1) (hi' : i ≠ 3) :
        e b = i ↔ f b = i := by
      rcases hchange b hb with h | h
      · rw [h]
      · rw [h]
        have hfix : Equiv.swap (1 : Fin 6) 3 i = i := Equiv.swap_apply_of_ne_of_ne hi hi'
        exact ⟨fun he' => (Equiv.swap (1 : Fin 6) 3).injective (he'.trans hfix.symm),
          fun he' => (congrArg (Equiv.swap (1 : Fin 6) 3) he').trans hfix⟩
    have heU (u : Fin G.n) (hu : u ∈ U) : e u = 0 :=
      (hkeep u (hUD hu) 0 (by decide) (by decide)).2 (hfU u hu)
    have heW (w : Fin G.n) (hw : w ∈ W) : e w = s w := by
      have hez := (hkeep z (hWD (by simp [W])) 2 (by decide) (by decide)).2 hfz
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h | h
      · rw [h, hep, hp]
      · rw [h, heq, hq]
      · rw [h, hez, hz]
      · rw [h, het]
    have hnot (b : Fin G.n) (hb : b ∈ D) (hbn : b ∉ N) : e b ≠ 0 ∧ e b ≠ 5 := by
      have hbase : f b ≠ 0 ∧ f b ≠ 5 := by
        rcases hRL b hb hbn with hr | hl
        · rcases hfR b hr with h | h <;> simp [h]
        · rcases hfL b hl with h | h <;> simp [h]
      exact ⟨fun h => hbase.1 ((hkeep b hb 0 (by decide) (by decide)).1 h),
        fun h => hbase.2 ((hkeep b hb 5 (by decide) (by decide)).1 h)⟩
    have hsafe (u : Fin G.n) (hu : u ∈ U) (hw : s u ∈ W.image s)
        (a : Fin G.n) (ha : a ∈ C u) (b : Fin G.n) (hb : b ∈ D)
        (hbn : b ∉ N) (hab : G.graph.Adj a b) : e b ≠ s u := by
      have hclass : s u = 1 ∨ s u = 2 ∨ (s t = 3 ∧ s u = 3) := by
        obtain ⟨w, hw, hwu⟩ := Finset.mem_image.mp hw
        simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with h | h | h | h
        · rw [h, hp] at hwu
          exact Or.inl hwu.symm
        · rw [h, hq] at hwu
          exact Or.inl hwu.symm
        · rw [h, hz] at hwu
          exact Or.inr (Or.inl hwu.symm)
        · rw [h] at hwu
          rcases ht with ht1 | ht3
          · exact Or.inl (hwu.symm.trans ht1)
          · exact Or.inr (Or.inr ⟨ht3, hwu.symm.trans ht3⟩)
      intro he'
      rcases hclass with hu1 | hu2 | ⟨ht3, hu3⟩
      · obtain ⟨ht3, hR'⟩ := h1 u hu hu1
        rcases hRL b hb hbn with hr | hl
        · exact hR' ⟨a, ha, b, hr, hab⟩
        · rw [hplain ht3, hu1] at he'
          rcases hfL b hl with h | h <;> simp [h] at he'
      · have hb2 := (hkeep b hb 2 (by decide) (by decide)).1 (he'.trans hu2)
        rcases hRL b hb hbn with hr | hl
        · rcases hfR b hr with h | h <;> simp [h] at hb2
        · exact h2 u hu hu2 ⟨a, ha, b, Finset.mem_filter.mpr ⟨hl, hb2⟩, hab⟩
      · rw [hplain ht3, hu3] at he'
        rcases hRL b hb hbn with hr | hl
        · rcases hfR b hr with h | h <;> simp [h] at he'
        · exact h3 u hu ht3 hu3 ⟨a, ha, b, Finset.mem_filter.mpr ⟨hl, he'⟩, hab⟩
    obtain ⟨d, hd, hmatch⟩ := extreme_split_transport G.graph D U W N e s
      hUN hWD hWN he heU heW hnot hsmall hconst hsafe
    refine extreme_split_no_matching_partition G T A B hcrit hsep hout s hs ⟨d, hd, ?_⟩
    intro a ha b hb
    rw [hT] at ha hb
    exact hmatch a ha b hb
  obtain ⟨g, k, ⟨hg, hgf, hgc, hgm, hg1⟩, ⟨hk, hkf, hkc, hkm, hk1⟩,
      hgz, hg3, hk2, hkt⟩ :=
    extreme_split_end_prescriptions G T A B U R p q z t l f
      hcrit hsep hout hA hn hT hdis hbound hpath hR hL hRT hLT hconn hzadj
      hf hfU hfp hfq hfz hft
  have hleft : ∃ u ∈ U, g u = 2 ∧
      ∃ a ∈ C u, ∃ b ∈ L.erase z, f b = 2 ∧ G.graph.Adj a b := by
    by_contra h
    refine impossible g hg hgf hgc hgm hg1 ?_ hg3
    rintro u hu hu2 ⟨a, ha, b, hb, hab⟩
    obtain ⟨hbL, hb2⟩ := Finset.mem_filter.mp hb
    have hbz : b ≠ z := fun he =>
      hgz u hu hu2 ⟨a, ha, b, Finset.mem_singleton.mpr he, hab⟩
    exact h ⟨u, hu, hu2, a, ha, b, Finset.mem_erase.mpr ⟨hbz, hbL⟩, hb2, hab⟩
  have hright : ∃ v ∈ U, k v = 3 ∧ k t = 3 ∧
      ∃ a ∈ C v, ∃ b ∈ L.erase t, f b = 3 ∧ G.graph.Adj a b := by
    by_contra h
    refine impossible k hk hkf hkc hkm hk1 hk2 ?_
    rintro v hv ht3 hv3 ⟨a, ha, b, hb, hab⟩
    obtain ⟨hbL, hb3⟩ := Finset.mem_filter.mp hb
    have hbt : b ≠ t := fun he =>
      hkt v hv ht3 hv3 ⟨a, ha, b, Finset.mem_singleton.mpr he, hab⟩
    exact h ⟨v, hv, hv3, ht3, a, ha, b, Finset.mem_erase.mpr ⟨hbt, hbL⟩, hb3, hab⟩
  obtain ⟨u, hu, hu2, huw⟩ := hleft
  obtain ⟨v, hv, hv3, ht3, hvw⟩ := hright
  exact ⟨g, k, u, v, hg, hk, hgf, hkf, hu, hv, hu2, hv3, ht3, huw, hvw⟩

end PaperFour.OrderingExtremeSplitEndWitnesses

#print axioms PaperFour.OrderingExtremeSplitEndWitnesses.ordering_extreme_split_end_witnesses
