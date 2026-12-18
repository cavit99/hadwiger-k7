import PaperFour.ReversibleResidualEndpointMisses
import PaperFour.ReversibleCommonEndpointMissClose
import PaperFour.ReversibleTwoResidualForcesOwnedRoutes
import PaperFour.ReversibleParallelRoutePartitionConflict
import PaperFour.ReversibleCrossedRoutePaletteConflict
import PaperFour.SwitchOne
import PaperFour.WalkNodup

namespace PaperFour.ReversibleSeparationOnActualRims
open C21 C21.Graph Finset
open scoped Classical
private theorem reversible_residual_carrier_facts
    (G : Graph) (S U : Finset (Fin G.n)) (hUS : U ⊆ S) :
    let C := fun u =>
      S.filter (fun v => Within G.graph (fun w => w ∈ S) u v)
    let F := U.image C
    (∀ u ∈ U, ∃ X ∈ F, u ∈ X) ∧
    (∀ X ∈ F,
      X ⊆ S ∧ (X ∩ U).Nonempty ∧
      (∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun w => w ∈ X) a b) ∧
      (∀ a ∈ X, ∀ b ∈ S, G.graph.Adj a b → b ∈ X)) ∧
    (∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → Disjoint X Y) ∧
    (U.card = 3 → ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      Within G.graph (fun w => w ∈ S) u v → F.card ≤ 2) := by
  classical
  intro C F
  have hmem (u v : Fin G.n) :
      v ∈ C u ↔ v ∈ S ∧ Within G.graph (fun w => w ∈ S) u v :=
    Finset.mem_filter
  have hroot (u : Fin G.n) (hu : u ∈ U) : u ∈ C u :=
    (hmem u u).2 ⟨hUS hu, Within.refl (hUS hu)⟩
  have heq {u v : Fin G.n}
      (p : Within G.graph (fun w => w ∈ S) u v) : C u = C v := by
    ext z
    rw [hmem u z, hmem v z]
    exact ⟨fun ⟨hz, q⟩ => ⟨hz, p.reverse.trans q⟩,
      fun ⟨hz, q⟩ => ⟨hz, p.trans q⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    exact ⟨C u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, hroot u hu⟩
  · intro X hX
    obtain ⟨u, hu, hXeq⟩ := Finset.mem_image.mp hX
    rw [← hXeq]
    have hclosed : ∀ a ∈ C u, ∀ b ∈ S, G.graph.Adj a b → b ∈ C u := by
      intro a ha b hb e
      exact (hmem u b).2 ⟨hb, ((hmem u a).1 ha).2.step e hb⟩
    have hlift {z : Fin G.n} (q : Within G.graph (fun w => w ∈ S) u z) :
        Within G.graph (fun w => w ∈ C u) u z := by
      induction q with
      | refl _ => exact Within.refl (hroot u hu)
      | step q e hz ih => exact ih.step e (hclosed _ ih.finish _ hz e)
    refine ⟨fun a ha => ((hmem u a).1 ha).1,
      ⟨u, Finset.mem_inter.mpr ⟨hroot u hu, hu⟩⟩, ?_, hclosed⟩
    intro a ha b hb
    exact (hlift ((hmem u a).1 ha).2).reverse.trans (hlift ((hmem u b).1 hb).2)
  · intro X hX Y hY hne
    obtain ⟨u, hu, hXeq⟩ := Finset.mem_image.mp hX
    obtain ⟨v, hv, hYeq⟩ := Finset.mem_image.mp hY
    refine Finset.disjoint_left.mpr ?_
    intro z hzX hzY
    rw [← hXeq] at hzX
    rw [← hYeq] at hzY
    exact hne (hXeq.symm.trans
      ((heq (((hmem u z).1 hzX).2.trans ((hmem v z).1 hzY).2.reverse)).trans hYeq))
  · intro hcard u hu v hv huv p
    have himage : F = (U.erase v).image C := by
      ext X
      change X ∈ U.image C ↔ X ∈ (U.erase v).image C
      constructor
      · intro hX
        obtain ⟨w, hw, hwX⟩ := Finset.mem_image.mp hX
        apply Finset.mem_image.mpr
        by_cases hwv : w = v
        · refine ⟨u, Finset.mem_erase.mpr ⟨huv, hu⟩, (heq p).trans ?_⟩
          simpa only [hwv] using hwX
        · exact ⟨w, Finset.mem_erase.mpr ⟨hwv, hw⟩, hwX⟩
      · intro hX
        obtain ⟨w, hw, hwX⟩ := Finset.mem_image.mp hX
        exact Finset.mem_image.mpr ⟨w, (Finset.mem_erase.mp hw).2, hwX⟩
    calc
      F.card = ((U.erase v).image C).card := congrArg Finset.card himage
      _ ≤ (U.erase v).card := Finset.card_image_le
      _ = 2 := by rw [Finset.card_erase_of_mem hv, hcard]
private theorem reversible_walk_support_connected
    {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    {x y : V} (l : H.Walk x y) (hl : l.IsPath) :
    let L := l.support.toFinset
    let conn := fun (S : Finset V) =>
      ∀ a ∈ S, ∀ b ∈ S, Within H (fun w => w ∈ S) a b
    conn L ∧ conn (L.erase x) ∧ conn (L.erase y) := by
  intro L conn
  have hroot {a b : V} (p : H.Walk a b) :
      ∀ z ∈ p.support, Within H (fun w => w ∈ p.support) a z := by
    induction p with
    | @nil u =>
      intro z hz
      change z ∈ [u] at hz
      have he : z = u := by simpa using hz
      subst z
      exact Within.refl hz
    | @cons a c b e q ih =>
      intro z hz
      change z ∈ a :: q.support at hz
      have ha : a ∈ (SimpleGraph.Walk.cons e q).support := by
        change a ∈ a :: q.support
        exact List.mem_cons.mpr (Or.inl rfl)
      rcases List.mem_cons.mp hz with he | hz
      · rw [he]
        exact Within.refl ha
      · have hq : Within H (fun w => w ∈ (SimpleGraph.Walk.cons e q).support) c z :=
          (ih z hz).mono (fun _ hw => List.mem_cons.mpr (Or.inr hw))
        exact ((Within.refl ha).step e hq.start).trans hq
  have hconn {a b : V} (p : H.Walk a b) : conn p.support.toFinset := by
    intro i hi j hj
    exact ((hroot p i (List.mem_toFinset.mp hi)).reverse.trans
      (hroot p j (List.mem_toFinset.mp hj))).mono
        (fun _ hw => List.mem_toFinset.mpr hw)
  have herase {a b : V} (p : H.Walk a b) (hn : p.support.Nodup) :
      conn (p.support.toFinset.erase a) := by
    cases p with
    | nil =>
      intro i hi
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
      exact (hne (by simpa [SimpleGraph.Walk.support] using List.mem_toFinset.mp hm)).elim
    | @cons a c b e q =>
      have hnot : a ∉ q.support := (List.nodup_cons.mp hn).1
      have heq : (SimpleGraph.Walk.cons e q).support.toFinset.erase a =
          q.support.toFinset := by
        ext z
        change z ∈ (a :: q.support).toFinset.erase a ↔ z ∈ q.support.toFinset
        simp only [Finset.mem_erase, List.mem_toFinset, List.mem_cons]
        constructor
        · rintro ⟨hne, he | hz⟩
          · exact (hne he).elim
          · exact hz
        · intro hz
          refine ⟨?_, Or.inr hz⟩
          intro he
          rw [he] at hz
          exact hnot hz
      rw [heq]
      exact hconn q
  have hn : l.support.Nodup := by
    first
    | exact hl.support_nodup
    | exact hl
    | exact hl.1
    | simpa only [SimpleGraph.Walk.isPath_def] using hl
  have hrev : l.reverse.support = l.support.reverse := by
    first
    | exact l.support_reverse
    | exact SimpleGraph.Walk.support_reverse l
    | simp
  have hnr : l.reverse.support.Nodup := by
    rw [hrev]
    simpa using hn
  have hsets : l.reverse.support.toFinset = l.support.toFinset := by
    ext z
    simp only [List.mem_toFinset, hrev, List.mem_reverse]
  have hend := herase l.reverse hnr
  rw [hsets] at hend
  exact ⟨hconn l, herase l hn, hend⟩
private theorem reversible_select_crossed_carriers
    (G : Graph) (F : Finset (Finset (Fin G.n))) (y t : Fin G.n)
    (hcard : F.card = 2)
    (hy : ∃ X ∈ F, ∀ a ∈ X, ¬ G.graph.Adj a y)
    (ht : ∃ Y ∈ F, ∀ a ∈ Y, ¬ G.graph.Adj a t)
    (hclose : ∀ X Y, F = {X, Y} →
      (∀ a ∈ X, ¬ G.graph.Adj a y ∧ ¬ G.graph.Adj a t) → False) :
    ∃ X Y, F = {X, Y} ∧ X ≠ Y ∧
      (∃ a ∈ X, G.graph.Adj a t) ∧ (∃ a ∈ Y, G.graph.Adj a y) ∧
      (∀ a ∈ X, ¬ G.graph.Adj a y) ∧ (∀ a ∈ Y, ¬ G.graph.Adj a t) := by
  classical
  have hpair {M N : Finset (Fin G.n)} (hM : M ∈ F) (hN : N ∈ F) (hne : M ≠ N) :
      F = {M, N} := by
    have hsub : ({M, N} : Finset (Finset (Fin G.n))) ⊆ F := by
      intro Z hZ
      rcases Finset.mem_insert.mp hZ with he | he
      · rw [he]
        exact hM
      · rw [Finset.mem_singleton.mp he]
        exact hN
    have hm : M ∉ ({N} : Finset (Finset (Fin G.n))) := by
      simpa only [Finset.mem_singleton] using hne
    have hc : ({M, N} : Finset (Finset (Fin G.n))).card = 2 := by
      first
      | rw [Finset.card_insert_of_notMem hm, Finset.card_singleton]
      | rw [Finset.card_insert_of_not_mem hm, Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hc])).symm
  obtain ⟨X, hX, hXy⟩ := hy
  obtain ⟨Y, hY, hYt⟩ := ht
  have hne : X ≠ Y := by
    intro he
    have hother : ∃ Z ∈ F, Z ≠ X := by
      by_contra h
      have hsub : F ⊆ {X} := by
        intro Z hZ
        exact Finset.mem_singleton.mpr (by
          by_contra hz
          exact h ⟨Z, hZ, hz⟩)
      have hc := Finset.card_le_card hsub
      rw [hcard, Finset.card_singleton] at hc
      omega
    obtain ⟨Z, hZ, hZX⟩ := hother
    apply hclose X Z (hpair hX hZ hZX.symm)
    intro a ha
    exact ⟨hXy a ha, hYt a (he ▸ ha)⟩
  have hXY := hpair hX hY hne
  refine ⟨X, Y, hXY, hne, ?_, ?_, hXy, hYt⟩
  · by_contra h
    exact hclose X Y hXY (fun a ha => ⟨hXy a ha, fun e => h ⟨a, ha, e⟩⟩)
  · by_contra h
    exact hclose Y X (hpair hY hX hne.symm)
      (fun a ha => ⟨fun e => h ⟨a, ha, e⟩, hYt a ha⟩)
private theorem reversible_switch_root
    (G : Graph) (D S T U : Finset (Fin G.n)) (c : Fin G.n → Fin 6)
    (u : Fin G.n) (huD : u ∈ D) (huU : u ∈ U) (hzero : c u = 0)
    (hproper : ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → c a ≠ c b)
    (hsub : ∀ v ∈ D, c v = 0 ∨ c v = 5 → v ∈ S)
    (hroots : ∀ v ∈ T, c v = 0 ∨ c v = 5 → v ∈ U)
    (hsep : ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
      ¬ Within G.graph (fun w => w ∈ S) a b) :
    ∃ d : Fin G.n → Fin 6,
      (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → d a ≠ d b) ∧
      d u = 5 ∧ (∀ v ∈ T, v ≠ u → d v = c v) := by
  classical
  let reach := fun v =>
    Within G.graph (fun w => w ∈ D ∧ (c w = 0 ∨ c w = 5)) u v
  let d := fun v => if reach v then Equiv.swap (0 : Fin 6) 5 (c v) else c v
  have hflip (v : Fin G.n) (hv : reach v) :
      Equiv.swap (0 : Fin 6) 5 (c v) = 0 ∨
        Equiv.swap (0 : Fin 6) 5 (c v) = 5 := by
    rcases hv.finish.2 with h | h
    · right
      simp [h]
    · left
      simp [h]
  refine ⟨d, ?_, ?_, ?_⟩
  · intro a ha b hb e
    by_cases hA : reach a <;> by_cases hB : reach b
    · simp only [d, if_pos hA, if_pos hB]
      exact fun he => hproper a ha b hb e ((Equiv.swap (0 : Fin 6) 5).injective he)
    · simp only [d, if_pos hA, if_neg hB]
      intro he
      have hp : c b = 0 ∨ c b = 5 := by
        rw [← he]
        exact hflip a hA
      exact hB (hA.step e ⟨hb, hp⟩)
    · simp only [d, if_neg hA, if_pos hB]
      intro he
      have hp : c a = 0 ∨ c a = 5 := by
        rw [he]
        exact hflip b hB
      exact hA (hB.step e.symm ⟨ha, hp⟩)
    · simpa only [d, if_neg hA, if_neg hB] using hproper a ha b hb e
  · have hr : reach u := Within.refl ⟨huD, Or.inl hzero⟩
    simp [d, hr, hzero]
  · intro v hv hne
    have hr : ¬ reach v := by
      intro p
      exact hsep u huU v (hroots v hv p.finish.2) hne.symm
        (p.mono (fun w hw => hsub w hw.1 hw.2))
    simp only [d, if_neg hr]
private theorem reversible_rim_palette_partition
    {V : Type*} [DecidableEq V] (T U P M : Finset V) (y t : V)
    (c : V → Fin 6) (hT : T = U ∪ P ∪ {y, t})
    (hsmall : ∀ a ∈ U, a ∉ M → ∀ b ∈ U, b ∉ M → a = b)
    (hzero : ∀ a ∈ M, c a = 0)
    (hfive : ∀ a ∈ U, a ∉ M → c a = 5)
    (hone : ∀ a ∈ P, c a = 1)
    (hy : c y = 2) (ht : c t = 1 ∨ c t = 3) :
    let Q := if c t = 1 then insert t P else P
    ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
      (c a = c b ↔ ∃ J ∈ ({M, Q} : Finset (Finset V)), a ∈ J ∧ b ∈ J) := by
  intro Q
  have hQ (a : V) (ha : a ∈ Q) : c a = 1 := by
    by_cases h : c t = 1
    · change a ∈ (if c t = 1 then insert t P else P) at ha
      rw [if_pos h] at ha
      rcases Finset.mem_insert.mp ha with he | hp
      · exact he ▸ h
      · exact hone a hp
    · exact hone a (by simpa only [Q, if_neg h] using ha)
  have hpQ (a : V) (ha : a ∈ P) : a ∈ Q := by
    by_cases h : c t = 1
    · simpa only [Q, if_pos h] using
        (Finset.mem_insert.mpr (Or.inr ha) : a ∈ insert t P)
    · simpa only [Q, if_neg h] using ha
  have hcases (a : V) (ha : a ∈ T) :
      (a ∈ M ∧ c a = 0) ∨ (a ∈ Q ∧ c a = 1) ∨
      (a = y ∧ c a = 2) ∨ (a = t ∧ c a = 3) ∨
      ((a ∈ U ∧ a ∉ M) ∧ c a = 5) := by
    rw [hT] at ha
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp ha with hu | hp
      · by_cases hm : a ∈ M
        · exact Or.inl ⟨hm, hzero a hm⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hu, hm⟩, hfive a hu hm⟩)))
      · exact Or.inr (Or.inl ⟨hpQ a hp, hone a hp⟩)
    · rcases Finset.mem_insert.mp ha with he | he
      · exact Or.inr (Or.inr (Or.inl ⟨he, he ▸ hy⟩))
      · have hat : a = t := Finset.mem_singleton.mp he
        rcases ht with h | h
        · have hmem : t ∈ Q := by simp [Q, h]
          exact Or.inr (Or.inl ⟨hat ▸ hmem, hat ▸ h⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hat, hat ▸ h⟩)))
  intro a ha b hb hne
  constructor
  · intro hab
    rcases hcases a ha with ⟨hA, hca⟩ | ⟨hA, hca⟩ | ⟨hA, hca⟩ | ⟨hA, hca⟩ | ⟨hA, hca⟩ <;>
      rcases hcases b hb with ⟨hB, hcb⟩ | ⟨hB, hcb⟩ | ⟨hB, hcb⟩ | ⟨hB, hcb⟩ | ⟨hB, hcb⟩
    all_goals
      first
      | exact ⟨M, by simp, hA, hB⟩
      | exact ⟨Q, by simp, hA, hB⟩
      | exact (hne (hA.trans hB.symm)).elim
      | exact (hne (hsmall a hA.1 hA.2 b hB.1 hB.2)).elim
      | exfalso
        rw [hca, hcb] at hab
        revert hab
        decide
  · rintro ⟨J, hJ, haJ, hbJ⟩
    rcases Finset.mem_insert.mp hJ with he | he
    · rw [he] at haJ hbJ
      exact (hzero a haJ).trans (hzero b hbJ).symm
    · have hJQ : J = Q := Finset.mem_singleton.mp he
      rw [hJQ] at haJ hbJ
      exact (hQ a haJ).trans (hQ b hbJ).symm
private theorem reversible_own_rim_and_erase
    (G : Graph) (A T U P S : Finset (Fin G.n)) (y t : Fin G.n)
    (c : Fin G.n → Fin 6) (hT : T = U ∪ P ∪ {y, t})
    (hdisj : Disjoint U (P ∪ {y, t}))
    (hproper : ∀ a ∈ A ∪ T, ∀ b ∈ A ∪ T, G.graph.Adj a b → c a ≠ c b)
    (hzero : ∀ a ∈ U, c a = 0) (hone : ∀ a ∈ P, c a = 1)
    (hy : c y = 2) (ht : c t = 1 ∨ c t = 3)
    (hsub : ∀ a ∈ A ∪ T, c a = 0 ∨ c a = 5 → a ∈ S) :
    let Q := if c t = 1 then insert t P else P
    let own := fun M =>
      ∃ d : Fin G.n → Fin 6,
        (∀ a ∈ A ∪ T, ∀ b ∈ A ∪ T, G.graph.Adj a b → d a ≠ d b) ∧
        ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
          (d a = d b ↔ ∃ J ∈ ({M, Q} : Finset (Finset (Fin G.n))), a ∈ J ∧ b ∈ J)
    own U ∧ ((∀ a ∈ U, ∀ b ∈ U, a ≠ b →
      ¬ Within G.graph (fun w => w ∈ S) a b) → ∀ u ∈ U, own (U.erase u)) := by
  classical
  intro Q own
  refine ⟨⟨c, hproper, ?_⟩, ?_⟩
  · exact reversible_rim_palette_partition T U P U y t c hT
      (fun _ ha hna _ _ _ => (hna ha).elim) hzero
      (fun _ ha hna => (hna ha).elim) hone hy ht
  · intro hsep u hu
    have hUT : U ⊆ T := by
      intro a ha
      rw [hT]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ha)))
    have hrestT : P ∪ {y, t} ⊆ T := by
      intro a ha
      rw [hT]
      rcases Finset.mem_union.mp ha with hp | he
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hp)))
      · exact Finset.mem_union.mpr (Or.inr he)
    have hroots : ∀ a ∈ T, c a = 0 ∨ c a = 5 → a ∈ U := by
      intro a ha hc
      rw [hT] at ha
      rcases Finset.mem_union.mp ha with ha | ha
      · rcases Finset.mem_union.mp ha with hU | hP
        · exact hU
        · exfalso
          rw [hone a hP] at hc
          revert hc
          decide
      · rcases Finset.mem_insert.mp ha with he | he
        · exfalso
          rw [he, hy] at hc
          revert hc
          decide
        · have he' : a = t := Finset.mem_singleton.mp he
          exfalso
          rcases ht with h | h <;> rw [he', h] at hc <;> revert hc <;> decide
    obtain ⟨d, hd, hdu, hsame⟩ := reversible_switch_root G (A ∪ T) S T U c u
      (Finset.mem_union.mpr (Or.inr (hUT hu))) hu (hzero u hu)
      hproper hsub hroots hsep
    have hrest (a : Fin G.n) (ha : a ∈ P ∪ {y, t}) : d a = c a := by
      apply hsame a (hrestT ha)
      intro he
      exact Finset.disjoint_left.mp hdisj hu (he ▸ ha)
    have hdy := hrest y (Finset.mem_union.mpr (Or.inr (by simp)))
    have hdt := hrest t (Finset.mem_union.mpr (Or.inr (by simp)))
    have hrem (a : Fin G.n) (ha : a ∈ U) (hna : a ∉ U.erase u) : a = u := by
      by_contra h
      exact hna (Finset.mem_erase.mpr ⟨h, ha⟩)
    refine ⟨d, hd, ?_⟩
    have hpart := reversible_rim_palette_partition T U P (U.erase u) y t d hT
      (fun a ha hna b hb hnb => (hrem a ha hna).trans (hrem b hb hnb).symm)
      (fun a ha => (hsame a (hUT (Finset.mem_erase.mp ha).2)
        (Finset.mem_erase.mp ha).1).trans (hzero a (Finset.mem_erase.mp ha).2))
      (fun a ha hna => (congrArg d (hrem a ha hna)).trans hdu)
      (fun a ha => (hrest a (Finset.mem_union.mpr (Or.inl ha))).trans (hone a ha))
      (hdy.trans hy) (by rwa [hdt])
    simpa only [hdt] using hpart
theorem reversible_separation_on_actual_rims : ∀ (G : Graph) (T A B U P R : Finset (Fin G.n)) (y t : Fin G.n) (l : G.graph.Walk y t) (f g : Fin G.n → Fin 6), let D := A ∪ T; let L := l.support.toFinset; let proper := fun (c : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → c a ≠ c b; let own := fun (N : Finset (Finset (Fin G.n))) => ∃ c : Fin G.n → Fin 6, proper c ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (c a = c b ↔ ∃ J ∈ N, a ∈ J ∧ b ∈ J); SevenColour.CriticalAt 6 G → G.Separated A B → (∀ a, a ∈ T ↔ a ∉ A ∧ a ∉ B) → T = U ∪ P ∪ {y,t} → Disjoint U (P ∪ {y,t}) → Disjoint P {y,t} → y ≠ t → U.card = 3 → P.card = 2 → G.graph.IsIndepSet (↑U : Set (Fin G.n)) → G.graph.IsIndepSet (↑(insert t P) : Set (Fin G.n)) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → (∃ p ∈ P, G.graph.Adj y p) → proper f → proper g → (∀ u ∈ U, g u = 0) → (∀ p ∈ P, g p = 1 ∧ f p = 1) → g y = 2 → g t = 3 → f t = 1 → (∀ a ∈ D, f a = g a ∨ f a = Equiv.swap (1 : Fin 6) 3 (g a)) → l.IsPath → R ⊆ D → L ⊆ D → R ∩ T = P → L ∩ T = {y,t} → (∀ a ∈ R, ∀ b ∈ R, Within G.graph (fun w => w ∈ R) a b) → (∀ a ∈ R, g a = 1 ∨ g a = 4) → (∀ a ∈ L, g a = 2 ∨ g a = 3) → (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ Within G.graph (fun a => a ∈ D \ (R ∪ L)) u v) ∧ (∀ u ∈ U, own {U.erase u,P} ∧ own {U.erase u,insert t P}) := by
  classical
  intro G T A B U P R y t l f g D L proper own hcrit hAB hpartition hT hUP hPyt
    hyt hUcard hPcard hUind htPind hα hyp hproperf hproperg hgU hfgP hgy hgt hft
    hswitch hl hRD hLD hRT hLT hconnR hgR hgL
  let S := D \ (R ∪ L)
  let sep := ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ Within G.graph (fun a => a ∈ S) u v
  have hUT : U ⊆ T := by
    intro a ha
    rw [hT]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ha)))
  have hyT : y ∈ T := by rw [hT]; simp
  have htT : t ∈ T := by rw [hT]; simp
  have hfixed (i : Fin 6) (hi : i = 0 ∨ i = 5) :
      Equiv.swap (1 : Fin 6) 3 i = i := by
    rcases hi with rfl | rfl <;> apply Equiv.swap_apply_of_ne_of_ne <;> decide
  have hpal (a : Fin G.n) (ha : a ∈ D) :
      (f a = 0 ∨ f a = 5) ↔ (g a = 0 ∨ g a = 5) := by
    rcases hswitch a ha with h | h
    · rw [h]
    · have he : Equiv.swap (1 : Fin 6) 3 (f a) = g a := by rw [h]; simp
      exact ⟨fun hf => (he.symm.trans (hfixed _ hf)) ▸ hf,
        fun hg => ((h.trans (hfixed _ hg)).symm) ▸ hg⟩
  have hfU (a : Fin G.n) (ha : a ∈ U) : f a = 0 := by
    rcases hswitch a (Finset.mem_union.mpr (Or.inr (hUT ha))) with h | h
    · exact h.trans (hgU a ha)
    · exact (h.trans (hfixed _ (Or.inl (hgU a ha)))).trans (hgU a ha)
  have hfy : f y = 2 := by
    rcases hswitch y (Finset.mem_union.mpr (Or.inr hyT)) with h | h
    · exact h.trans hgy
    · rw [h, hgy]
      apply Equiv.swap_apply_of_ne_of_ne <;> decide
  have hgS (a : Fin G.n) (ha : a ∈ D) (hc : g a = 0 ∨ g a = 5) : a ∈ S := by
    refine Finset.mem_sdiff.mpr ⟨ha, ?_⟩
    intro hm
    rcases Finset.mem_union.mp hm with hr | hL
    · rcases hgR a hr with h | h <;> rw [h] at hc <;> revert hc <;> decide
    · rcases hgL a hL with h | h <;> rw [h] at hc <;> revert hc <;> decide
  have hUS : U ⊆ S := fun a ha =>
    hgS a (Finset.mem_union.mpr (Or.inr (hUT ha))) (Or.inl (hgU a ha))
  have hRL : Disjoint R L := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    rcases hgR a ha with hr | hr <;> rcases hgL a hb with hL | hL <;>
      rw [hr] at hL <;> revert hL <;> decide
  have hLDR : L ⊆ D \ R := fun a ha =>
    Finset.mem_sdiff.mpr ⟨hLD ha, fun hr => Finset.disjoint_left.mp hRL hr ha⟩
  have hgP (p : Fin G.n) (hp : p ∈ P) : g p = 1 := (hfgP p hp).1
  have hfP (p : Fin G.n) (hp : p ∈ P) : f p = 1 := (hfgP p hp).2
  have hownG : own {U, P} ∧ (sep → ∀ u ∈ U, own {U.erase u, P}) := by
    simpa [own, proper, D, sep, hgt] using
      (reversible_own_rim_and_erase G A T U P S y t g hT hUP hproperg hgU
        hgP hgy (Or.inr hgt) hgS)
  have hownF : own {U, insert t P} ∧ (sep → ∀ u ∈ U, own {U.erase u, insert t P}) := by
    simpa [own, proper, D, sep, hft] using
      (reversible_own_rim_and_erase G A T U P S y t f hT hUP hproperf hfU
        hfP hfy (Or.inl hft) (fun a ha h => hgS a ha ((hpal a ha).1 h)))
  have hsep : sep := by
    intro u hu v hv huv hp
    let I := U.image (fun a => S.filter (fun b => Within G.graph (fun w => w ∈ S) a b))
    obtain ⟨hcover, hcarrier, hdisj, hcount⟩ := reversible_residual_carrier_facts G S U hUS
    obtain ⟨hconnL, hconnLy, hconnLt⟩ := reversible_walk_support_connected G.graph l hl
    obtain ⟨hcard, hmissY, hmissT⟩ :=
      ReversibleResidualEndpointMisses.reversible_residual_endpoint_misses G T A B U P R L y t f g
        hcrit hAB hpartition hT hUP hPyt hyt hUcard hPcard hUind htPind hα hyp hproperf
        hproperg hgU hfgP hgy hgt hft hswitch hRD hLD hRT hLT hconnR hconnL
        hconnLy hconnLt hgR hgL (hcount hUcard u hu v hv huv hp)
    have hdata (X Y : Finset (Fin G.n)) (he : I = {X, Y}) :
        ∀ W ∈ [X, Y], W ⊆ S ∧ (W ∩ U).Nonempty ∧
          (∀ a ∈ W, ∀ b ∈ W, Within G.graph (fun w => w ∈ W) a b) ∧
          (∀ a ∈ W, ∀ b ∈ S, G.graph.Adj a b → b ∈ W) := by
      intro W hW
      apply hcarrier W
      change W ∈ I
      rw [he]
      simpa using hW
    have hcoverXY (X Y : Finset (Fin G.n)) (he : I = {X, Y}) : U ⊆ X ∪ Y := by
      intro a ha
      obtain ⟨W, hW, haW⟩ := hcover a ha
      change W ∈ I at hW
      rw [he] at hW
      rcases Finset.mem_insert.mp hW with h | h
      · exact Finset.mem_union.mpr (Or.inl (h ▸ haW))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mp h ▸ haW))
    have hclose (X Y : Finset (Fin G.n)) (he : I = {X, Y})
        (hmiss : ∀ a ∈ X, ¬ G.graph.Adj a y ∧ ¬ G.graph.Adj a t) : False := by
      by_cases hne : X = Y
      · have hc : I.card = 2 := hcard
        rw [he, hne] at hc
        simpa using hc
      · have hd : Disjoint X Y :=
          hdisj X (show X ∈ I by rw [he]; simp) Y (show Y ∈ I by rw [he]; simp) hne
        exact ReversibleCommonEndpointMissClose.reversible_common_endpoint_miss_close
          G T A B U P R X Y y t l f g hcrit hAB hpartition hT hUP hPyt hyt hUcard
          hPcard htPind hα hyp hproperf hproperg hgU hfgP hgy hgt hft hswitch hl hRD hLD
          hRT hLT hRL hconnR hgR hgL hd (hcoverXY X Y he) (hdata X Y he) hmiss
    obtain ⟨X, Y, he, hne, hXt, hYy, hXy, hYt⟩ :=
      reversible_select_crossed_carriers G I y t hcard hmissY hmissT hclose
    have hd : Disjoint X Y :=
      hdisj X (show X ∈ I by rw [he]; simp) Y (show Y ∈ I by rw [he]; simp) hne
    have hcov := hcoverXY X Y he
    have hdataXY := hdata X Y he
    obtain ⟨hXS, hXU, hconnX, hclosedX⟩ := hdataXY X (by simp)
    obtain ⟨hYS, hYU, hconnY, hclosedY⟩ := hdataXY Y (by simp)
    let touch := fun (M N : Finset (Fin G.n)) => ∃ a ∈ M, ∃ b ∈ N, G.graph.Adj a b
    have htYP : touch {y} P := by simpa [touch] using hyp
    have htXt : touch X {t} := by simpa [touch] using hXt
    have htYy : touch Y {y} := by simpa [touch] using hYy
    have hnXy : ¬ touch X {y} := by simpa [touch] using hXy
    have hnYt : ¬ touch Y {t} := by simpa [touch] using hYt
    have hXYS : X ∪ Y ⊆ S := fun a ha => (Finset.mem_union.mp ha).elim (@hXS a) (@hYS a)
    have hXYDR : X ∪ Y ⊆ D \ R := by
      intro a ha
      obtain ⟨haD, haRL⟩ := Finset.mem_sdiff.mp (hXYS ha)
      exact Finset.mem_sdiff.mpr ⟨haD, fun hr => haRL (Finset.mem_union.mpr (Or.inl hr))⟩
    have hXYT : (X ∪ Y) ∩ T = U := by
      ext a
      constructor
      · intro ha
        obtain ⟨hxy, hat⟩ := Finset.mem_inter.mp ha
        have hnot := (Finset.mem_sdiff.mp (hXYS hxy)).2
        rw [hT] at hat
        rcases Finset.mem_union.mp hat with hat | hat
        · rcases Finset.mem_union.mp hat with hu' | hp'
          · exact hu'
          · rw [← hRT] at hp'
            exact (hnot (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hp').1))).elim
        · rw [← hLT] at hat
          exact (hnot (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hat).1))).elim
      · intro ha
        exact Finset.mem_inter.mpr ⟨hcov ha, hUT ha⟩
    obtain ⟨F, K, hFK, hconnF, hconnK, hroutes⟩ :=
      ReversibleTwoResidualForcesOwnedRoutes.reversible_two_residual_forces_owned_routes
        G T A B U P R X Y y t l f g hcrit hAB hpartition hT hUP hPyt hyt hUcard hPcard
        hα htYP hproperf hproperg hgU hfgP hgy hgt hft hswitch hl hRD hLDR hRT hLT
        hconnR hgR hgL hd hcov hdataXY htXt htYy hnXy hnYt
    rcases hroutes with ⟨hF, hyF, htF, hK, hKX, hKY⟩ | ⟨hF, hK, hyF, htK, hFX, hKY⟩
    · exact ReversibleParallelRoutePartitionConflict.reversible_parallel_route_partition_conflict
        G T A B U P R X Y F K y t hcrit hAB hpartition hT hUP hPyt hyt hUcard hPcard
        hα hyp hRD hRT hconnR hXYDR hXYT hconnX hconnY hF hyF htF hconnF hK hFK hconnK
        hKX hKY hownG.1 hownF.1
    · have hLDRXY : L ⊆ D \ (R ∪ X ∪ Y) := by
        intro a ha
        refine Finset.mem_sdiff.mpr ⟨hLD ha, ?_⟩
        intro hm
        rcases Finset.mem_union.mp hm with hm | haY
        · rcases Finset.mem_union.mp hm with haR | haX
          · exact Finset.disjoint_left.mp hRL haR ha
          · exact (Finset.mem_sdiff.mp (hXS haX)).2 (Finset.mem_union.mpr (Or.inr ha))
        · exact (Finset.mem_sdiff.mp (hYS haY)).2 (Finset.mem_union.mpr (Or.inr ha))
      exact ReversibleCrossedRoutePaletteConflict.reversible_crossed_route_palette_conflict
        G T A B U P R X Y F K y t l f g
        hcrit hAB hpartition hT hUP hPyt hyt hUcard hPcard hα htYP
        hproperf hproperg hgU hfgP hgy hgt hft hswitch
        hRD hRT hconnR hgR hLDRXY hgL hd hcov hdataXY
        (Finset.union_subset hF hK) hFK hyF htK hconnF hconnK hFX hKY htXt htYy
  exact ⟨hsep, fun u hu => ⟨hownG.2 hsep u hu, hownF.2 hsep u hu⟩⟩

end PaperFour.ReversibleSeparationOnActualRims

#print axioms PaperFour.ReversibleSeparationOnActualRims.reversible_separation_on_actual_rims
