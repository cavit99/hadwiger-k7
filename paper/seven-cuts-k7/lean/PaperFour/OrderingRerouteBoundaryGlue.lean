import PaperFour.Glue
import PaperFour.TripleDominate
import PaperFour.IntervalSwap
import PaperFour.ReachBlock

namespace PaperFour.OrderingRerouteBoundaryGlue
open C21 C21.Graph Finset
open scoped Classical
theorem reroute_component_geometry
    (G : Graph) (T A U R L X : Finset (Fin G.n))
    (p q z t : Fin G.n) (f : Fin G.n → Fin 6) :
    let D := A ∪ T
    let W := ({p,q,z,t} : Finset (Fin G.n))
    let N := D \ (R ∪ L)
    let C := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w)
    let S := fun u => (D \ L).filter
      (fun w => Within G.graph
        (fun a => a ∈ D \ L ∧ (f a = 0 ∨ f a = 2 ∨ f a = 3)) u w)
    let N' := D \ (X ∪ L)
    let E := fun u => N'.filter (fun w => Within G.graph (fun a => a ∈ N') u w)
    let touch := fun (F F' : Finset (Fin G.n)) =>
      ∃ a ∈ F, ∃ b ∈ F', G.graph.Adj a b
    T = U ∪ W →
    Disjoint U W →
    U.card = 3 →
    R ⊆ D →
    L ⊆ D \ R →
    R ∩ T = {p,q} →
    L ∩ T = {z,t} →
    (∀ a ∈ R, ∀ b ∈ R, Within G.graph (fun w => w ∈ R) a b) →
    X ⊆ D \ (L ∪ U.biUnion S) →
    p ∈ X →
    (∀ u ∈ U, f u = 0) →
    (∀ w ∈ R, f w = 1 ∨ f w = 4) →
    (U.image C).card = 3 →
    (∀ w ∈ W, w ∉ N) ∧
    (∀ u ∈ U, u ∈ C u ∧ u ∈ S u ∧ S u ⊆ C u ∧ S u ⊆ E u) ∧
    (∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Separated (C u) (C v)) ∧
    (∀ u ∈ U, ¬ touch (E u) X →
      E u = C u ∧
      ∀ a ∈ E u, ∀ b ∈ D \ L, G.graph.Adj a b → b ∈ E u) := by
  intro D W N C S N' E touch
  intro hT hUW hUcard hR hL hRT hLT hRconn hX hpX hUcol hRcol hCcard
  have hCm {u a : Fin G.n} :
      a ∈ C u ↔ Within G.graph (fun w => w ∈ N) u a := by
    change a ∈ N.filter _ ↔ _
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨h.finish, h⟩⟩
  have hSm {u a : Fin G.n} :
      a ∈ S u ↔ Within G.graph
        (fun w => w ∈ D \ L ∧ (f w = 0 ∨ f w = 2 ∨ f w = 3)) u a := by
    change a ∈ (D \ L).filter _ ↔ _
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨h.finish.1, h⟩⟩
  have hEm {u a : Fin G.n} :
      a ∈ E u ↔ Within G.graph (fun w => w ∈ N') u a := by
    change a ∈ N'.filter _ ↔ _
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨h.finish, h⟩⟩
  have hrestrict {P Q : Fin G.n → Prop} {a b : Fin G.n}
      (path : Within G.graph P a b) :
      (∀ w, Within G.graph P a w → Q w) → Within G.graph Q a b := by
    induction path with
    | refl ha =>
        intro hall
        exact .refl (hall _ (.refl ha))
    | step path adj hw ih =>
        intro hall
        exact .step (ih hall) adj (hall _ (.step path adj hw))
  have hRW {a : Fin G.n} (ha : a ∈ T) : a ∈ R ∪ L ↔ a ∈ W := by
    have hr : a ∈ R ↔ a = p ∨ a = q := by
      calc
        a ∈ R ↔ a ∈ R ∩ T :=
          ⟨fun h => mem_inter.mpr ⟨h, ha⟩, fun h => (mem_inter.mp h).1⟩
        _ ↔ _ := by rw [hRT]; simp
    have hl : a ∈ L ↔ a = z ∨ a = t := by
      calc
        a ∈ L ↔ a ∈ L ∩ T :=
          ⟨fun h => mem_inter.mpr ⟨h, ha⟩, fun h => (mem_inter.mp h).1⟩
        _ ↔ _ := by rw [hLT]; simp
    simp only [W, mem_union, mem_insert, mem_singleton, hr, hl]
    tauto
  have hNoff : N ⊆ D \ L := by
    intro a ha
    obtain ⟨hd, hn⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨hd, fun hl => hn (mem_union_right _ hl)⟩
  have hRoff : R ⊆ D \ L := by
    intro a ha
    exact mem_sdiff.mpr ⟨hR ha, fun hl => (mem_sdiff.mp (hL hl)).2 ha⟩
  have hNroot {u : Fin G.n} (hu : u ∈ U) : u ∈ N := by
    have hut : u ∈ T := by rw [hT]; exact mem_union_left _ hu
    exact mem_sdiff.mpr ⟨mem_union_right _ hut,
      fun h => (Finset.disjoint_left.mp hUW) hu ((hRW hut).mp h)⟩
  have hSroot {u : Fin G.n} (hu : u ∈ U) : u ∈ S u :=
    hSm.mpr (.refl ⟨hNoff (hNroot hu), Or.inl (hUcol u hu)⟩)
  have hSC {u : Fin G.n} : S u ⊆ C u := by
    intro a ha
    apply hCm.mpr
    refine hrestrict (hSm.mp ha) ?_
    intro b path
    obtain ⟨hb, hc⟩ := path.finish
    obtain ⟨hd, hl⟩ := mem_sdiff.mp hb
    refine mem_sdiff.mpr ⟨hd, ?_⟩
    intro h
    rcases mem_union.mp h with hr | hl'
    · rcases hRcol b hr with he | he <;> rw [he] at hc <;> revert hc <;> decide
    · exact hl hl'
  have hSE {u : Fin G.n} (hu : u ∈ U) : S u ⊆ E u := by
    intro a ha
    apply hEm.mpr
    refine hrestrict (hSm.mp ha) ?_
    intro b path
    obtain ⟨hd, hl⟩ := mem_sdiff.mp path.finish.1
    refine mem_sdiff.mpr ⟨hd, ?_⟩
    intro h
    rcases mem_union.mp h with hx | hl'
    · exact (mem_sdiff.mp (hX hx)).2
        (mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hSm.mpr path⟩))
    · exact hl hl'
  have hCeq {u v a : Fin G.n} (hu : a ∈ C u) (hv : a ∈ C v) : C u = C v := by
    apply Finset.ext
    intro b
    simp only [hCm]
    exact ⟨fun h => ((hCm.mp hv).trans (hCm.mp hu).reverse).trans h,
      fun h => ((hCm.mp hu).trans (hCm.mp hv).reverse).trans h⟩
  have hCi : Set.InjOn C (↑U : Set (Fin G.n)) :=
    Finset.card_image_iff.mp (hCcard.trans hUcard.symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw hn
    have hwt : w ∈ T := by rw [hT]; exact mem_union_right _ hw
    exact (mem_sdiff.mp hn).2 ((hRW hwt).mpr hw)
  · intro u hu
    exact ⟨hCm.mpr (.refl (hNroot hu)), hSroot hu, hSC, hSE hu⟩
  · intro u hu v hv huv
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro a ha hb
      exact huv (hCi hu hv (hCeq ha hb))
    · intro a ha b hb adj
      have hbu : b ∈ C u :=
        hCm.mpr (.step (hCm.mp ha) adj (hCm.mp hb).finish)
      exact huv (hCi hu hv (hCeq hbu hb))
  · intro u hu hmiss
    have hclosed : ∀ a ∈ E u, ∀ b ∈ D \ L, G.graph.Adj a b → b ∈ E u := by
      intro a ha b hb adj
      obtain ⟨hd, hl⟩ := mem_sdiff.mp hb
      have hx : b ∉ X := fun hx => hmiss ⟨a, ha, b, hx, adj⟩
      have hbn : b ∈ N' :=
        mem_sdiff.mpr ⟨hd, fun h => (mem_union.mp h).elim hx hl⟩
      exact hEm.mpr (.step (hEm.mp ha) adj hbn)
    have hfollow {P : Fin G.n → Prop} (hoff : ∀ w, P w → w ∈ D \ L)
        {a b : Fin G.n} (path : Within G.graph P a b) :
        a ∈ E u → b ∈ E u := by
      induction path with
      | refl _ => exact fun ha => ha
      | step _ adj hw ih =>
          intro ha
          exact hclosed _ (ih ha) _ (hoff _ hw) adj
    have hpR : p ∈ R := by
      have hp : p ∈ R ∩ T := by rw [hRT]; simp
      exact (mem_inter.mp hp).1
    have hEn {a : Fin G.n} (ha : a ∈ E u) : a ∈ N := by
      obtain ⟨hd, hn⟩ := mem_sdiff.mp (hEm.mp ha).finish
      refine mem_sdiff.mpr ⟨hd, ?_⟩
      intro h
      rcases mem_union.mp h with hr | hl
      · have hpE := hfollow (fun w hw => hRoff hw) (hRconn a hr p hpR) ha
        exact (mem_sdiff.mp (hEm.mp hpE).finish).2 (mem_union_left _ hpX)
      · exact hn (mem_union_right _ hl)
    refine ⟨Finset.Subset.antisymm ?_ ?_, hclosed⟩
    · intro a ha
      exact hCm.mpr (hrestrict (hEm.mp ha) (fun w path => hEn (hEm.mpr path)))
    · intro a ha
      exact hfollow (fun w hw => hNoff hw) (hCm.mp ha) (hSE hu (hSroot hu))
theorem reroute_local_prescriptions
    (G : Graph) (D U R L X : Finset (Fin G.n))
    (f d g : Fin G.n → Fin 6) (t : Fin G.n) :
    let N := D \ (R ∪ L)
    let C := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w)
    let S := fun u => (D \ L).filter
      (fun w => Within G.graph
        (fun a => a ∈ D \ L ∧ (f a = 0 ∨ f a = 2 ∨ f a = 3)) u w)
    let N' := D \ (X ∪ L)
    let E := fun u => N'.filter (fun w => Within G.graph (fun a => a ∈ N') u w)
    let touch := fun (F F' : Finset (Fin G.n)) =>
      ∃ a ∈ F, ∃ b ∈ F', G.graph.Adj a b
    let proper := fun (c : Fin G.n → Fin 6) =>
      ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → c a ≠ c b
    proper d →
    (∀ w ∈ D, ∀ j : Fin 6, j = 0 ∨ j = 2 ∨ j = 5 → (d w = j ↔ f w = j)) →
    (g t = 3 → d = f) →
    (∀ u ∈ U, g u = 1 → d = f) →
    (∀ u ∈ U, f u = 0) →
    (∀ w ∈ R, f w = 1 ∨ f w = 4) →
    (∀ w ∈ L, f w = 2 ∨ f w = 3) →
    (∀ u ∈ U, u ∈ C u ∧ u ∈ S u ∧ S u ⊆ C u ∧ S u ⊆ E u) →
    (∀ u ∈ U, ¬ touch (E u) X → E u = C u ∧
      ∀ a ∈ E u, ∀ b ∈ D \ L, G.graph.Adj a b → b ∈ E u) →
    (∀ u ∈ U, g u = 1 → ¬ touch (E u) X) →
    (∀ u ∈ U, g u = 2 → ∀ a ∈ E u, ∀ b ∈ L, f b = 2 → ¬ G.graph.Adj a b) →
    (∀ u ∈ U, g t = 3 → g u = 3 →
      ∀ a ∈ E u, ∀ b ∈ L, f b = 3 → ¬ G.graph.Adj a b) →
    ∀ u ∈ U, ∀ i : Fin 6,
      (i = 0 ∨ i = 5 ∨ (i = 1 ∧ g u = 1) ∨ (i = 2 ∧ g u = 2) ∨
        (i = 3 ∧ g t = 3 ∧ g u = 3)) →
      ∃ c, proper c ∧ c u = i ∧ ∀ a ∉ C u, c a = d a := by
  intro N C S N' E touch proper
  intro hd hkeep hmode3 hmode1 hUcol hRcol hLcol hroots hgeometry hmiss hban2 hban3
  intro u hu i hi
  have hCm {a : Fin G.n} : a ∈ C u ↔ Within G.graph (fun w => w ∈ N) u a := by
    change a ∈ N.filter _ ↔ _
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨h.finish, h⟩⟩
  have hSm {a : Fin G.n} : a ∈ S u ↔ Within G.graph
      (fun w => w ∈ D \ L ∧ (f w = 0 ∨ f w = 2 ∨ f w = 3)) u a := by
    change a ∈ (D \ L).filter _ ↔ _
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨h.finish.1, h⟩⟩
  obtain ⟨huC, huS, hSC, hSE⟩ := hroots u hu
  have hCD : C u ⊆ D := fun _ ha => (mem_sdiff.mp (hCm.mp ha).finish).1
  have hkeep0 {a : Fin G.n} (ha : a ∈ D) : d a = 0 ↔ f a = 0 :=
    hkeep a ha 0 (Or.inl rfl)
  have hdu : d u = 0 := (hkeep0 (hCD huC)).mpr (hUcol u hu)
  have hlocal (K : Finset (Fin G.n)) (j : Fin 6) (huK : u ∈ K) (hKC : K ⊆ C u)
      (hclose : ∀ a ∈ K, ∀ b ∈ D, G.graph.Adj a b → d b = 0 ∨ d b = j → b ∈ K) :
      ∃ c, proper c ∧ c u = j ∧ ∀ a ∉ C u, c a = d a := by
    let H := K.filter (fun w => d w = 0 ∨ d w = j)
    let Q := D.filter (fun w => d w ≠ 0 ∧ d w ≠ j)
    have hQ : ∀ w ∈ Q, d w ≠ 0 ∧ d w ≠ j :=
      fun _ hw => (mem_filter.mp hw).2
    have hHQ : H ⊆ D \ Q := by
      intro w hw
      obtain ⟨hwK, hwcol⟩ := mem_filter.mp hw
      exact mem_sdiff.mpr ⟨hCD (hKC hwK), fun hwQ =>
        hwcol.elim (hQ w hwQ).1 (hQ w hwQ).2⟩
    have hHclose : ∀ a ∈ H, ∀ b ∈ D \ Q, G.graph.Adj a b → b ∈ H := by
      intro a ha b hb adj
      obtain ⟨hbD, hbQ⟩ := mem_sdiff.mp hb
      have hbcol : d b = 0 ∨ d b = j := by
        by_contra hn
        exact hbQ (mem_filter.mpr ⟨hbD, fun h => hn (Or.inl h), fun h => hn (Or.inr h)⟩)
      exact mem_filter.mpr ⟨hclose a (mem_filter.mp ha).1 b hbD adj hbcol, hbcol⟩
    obtain ⟨c, hc, hswap, hfix, _⟩ :=
      IntervalSwap.interval_swap G D H Q d 0 j hHQ hHclose hQ hd
    refine ⟨c, hc, ?_, ?_⟩
    · have huH : u ∈ H := mem_filter.mpr ⟨huK, Or.inl hdu⟩
      rw [hswap u huH, hdu, Equiv.swap_apply_left]
    · intro a ha
      exact hfix a (fun haH => ha (hKC (mem_filter.mp haH).1))
  have hend (j : Fin 6) (hj : j = 2 ∨ j = 3)
      (hkeepj : ∀ b ∈ D, d b = j ↔ f b = j)
      (hban : ∀ a ∈ E u, ∀ b ∈ L, f b = j → ¬ G.graph.Adj a b) :
      ∃ c, proper c ∧ c u = j ∧ ∀ a ∉ C u, c a = d a := by
    refine hlocal (S u) j huS hSC ?_
    intro a ha b hb adj hc
    have hfcol : f b = 0 ∨ f b = j :=
      hc.imp (hkeep0 hb).mp (hkeepj b hb).mp
    have hbl : b ∉ L := by
      intro hbl
      rcases hfcol with hf0 | hfj
      · have h := hLcol b hbl
        rw [hf0] at h
        revert h
        decide
      · exact hban a (hSE ha) b hbl hfj adj
    have hpathcol : f b = 0 ∨ f b = 2 ∨ f b = 3 := by
      rcases hfcol with hf0 | hfj
      · exact Or.inl hf0
      · exact Or.inr (hj.imp (hfj.trans ·) (hfj.trans ·))
    exact hSm.mpr (.step (hSm.mp ha) adj ⟨mem_sdiff.mpr ⟨hb, hbl⟩, hpathcol⟩)
  rcases hi with hi | hi | ⟨hi, hg⟩ | ⟨hi, hg⟩ | ⟨hi, ht, hg⟩
  · subst i
    exact ⟨d, hd, hdu, fun _ _ => rfl⟩
  · subst i
    refine hlocal (C u) 5 huC (fun _ h => h) ?_
    intro a ha b hb adj hc
    have hfcol : f b = 0 ∨ f b = 5 :=
      hc.imp (hkeep0 hb).mp (hkeep b hb 5 (Or.inr (Or.inr rfl))).mp
    have hbn : b ∈ N := by
      refine mem_sdiff.mpr ⟨hb, ?_⟩
      intro h
      rcases mem_union.mp h with hr | hl
      · rcases hRcol b hr with he | he <;> rw [he] at hfcol <;> revert hfcol <;> decide
      · rcases hLcol b hl with he | he <;> rw [he] at hfcol <;> revert hfcol <;> decide
    exact hCm.mpr (.step (hCm.mp ha) adj hbn)
  · subst i
    obtain ⟨heq, hclosed⟩ := hgeometry u hu (hmiss u hu hg)
    have hdf := hmode1 u hu hg
    refine hlocal (E u) 1 ?_ ?_ ?_
    · rw [heq]
      exact huC
    · intro a ha
      simpa only [heq] using ha
    · intro a ha b hb adj hc
      apply hclosed a ha b _ adj
      refine mem_sdiff.mpr ⟨hb, ?_⟩
      intro hl
      rw [hdf] at hc
      rcases hLcol b hl with he | he <;> rw [he] at hc <;> revert hc <;> decide
  · subst i
    exact hend 2 (Or.inl rfl) (fun b hb => hkeep b hb 2 (Or.inr (Or.inl rfl)))
      (hban2 u hu hg)
  · subst i
    exact hend 3 (Or.inr rfl) (fun b _ => by rw [hmode3 ht]) (hban3 u hu ht hg)
private theorem reroute_patch_prescriptions
    (G : Graph) (D U : Finset (Fin G.n)) (C : Fin G.n → Finset (Fin G.n))
    (d k : Fin G.n → Fin 6)
    (hd : ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → d a ≠ d b)
    (hroot : ∀ u ∈ U, u ∈ C u)
    (hsep : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Separated (C u) (C v))
    (hlocal : ∀ u ∈ U, ∃ c : Fin G.n → Fin 6,
      (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → c a ≠ c b) ∧
      c u = k u ∧ ∀ a ∉ C u, c a = d a) :
    ∃ c : Fin G.n → Fin 6,
      (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → c a ≠ c b) ∧
      (∀ u ∈ U, c u = k u) ∧ (∀ a, (∀ u ∈ U, a ∉ C u) → c a = d a) := by
  classical
  let J := {u : Fin G.n // u ∈ U}
  have hex (u : J) := hlocal u u.property
  choose c hc hcu hfix using hex
  let c' (a : Fin G.n) :=
    if h : ∃ u : J, a ∈ C u then c (Classical.choose h) a else d a
  have hin (u : J) {a : Fin G.n} (ha : a ∈ C u) : c' a = c u a := by
    have h : ∃ v : J, a ∈ C v := ⟨u, ha⟩
    have he : Classical.choose h = u := by
      apply Subtype.ext
      by_contra hn
      exact (Finset.disjoint_left.mp
        (hsep _ (Classical.choose h).property _ u.property hn).1)
        (Classical.choose_spec h) ha
    simp only [c', dif_pos h, he]
  have hout {a : Fin G.n} (ha : ¬ ∃ u : J, a ∈ C u) : c' a = d a := by
    simp only [c', dif_neg ha]
  have hleft {a b : Fin G.n} (haD : a ∈ D) (hbD : b ∈ D)
      (adj : G.graph.Adj a b) (ha : ∃ u : J, a ∈ C u) : c' a ≠ c' b := by
    obtain ⟨u, hau⟩ := ha
    rw [hin u hau]
    by_cases hbu : b ∈ C u
    · rw [hin u hbu]
      exact hc u a haD b hbD adj
    · have hn : ¬ ∃ v : J, b ∈ C v := by
        rintro ⟨v, hbv⟩
        have huv : (u : Fin G.n) ≠ (v : Fin G.n) := by
          intro he
          exact hbu (by simpa only [he] using hbv)
        exact (hsep _ u.property _ v.property huv).2 a hau b hbv adj
      rw [hout hn, ← hfix u b hbu]
      exact hc u a haD b hbD adj
  refine ⟨c', ?_, ?_, ?_⟩
  · intro a haD b hbD adj
    by_cases ha : ∃ u : J, a ∈ C u
    · exact hleft haD hbD adj ha
    · by_cases hb : ∃ u : J, b ∈ C u
      · exact (hleft hbD haD adj.symm hb).symm
      · rw [hout ha, hout hb]
        exact hd a haD b hbD adj
  · intro u hu
    exact (hin ⟨u, hu⟩ (hroot u hu)).trans (hcu ⟨u, hu⟩)
  · intro a ha
    exact hout (fun ⟨u, hu⟩ => ha u u.property hu)

private theorem reroute_two_fresh (F : Finset (Fin 6)) (hF : F.card ≤ 2) :
    ∃ r : Fin 6, ∀ a ∈ F, ∀ b ∈ F, a ≠ r → b ≠ r → a = b := by
  classical
  by_cases he : F.Nonempty
  · obtain ⟨r, hr⟩ := he
    refine ⟨r, ?_⟩
    intro a ha b hb har hbr
    by_contra hab
    have hs : ({a,b,r} : Finset (Fin 6)) ⊆ F := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with h | h | h <;> rw [h] <;> assumption
    have hle := Finset.card_le_card hs
    have hthree : ({a,b,r} : Finset (Fin 6)).card = 3 := by
      simp [Finset.card_insert_of_notMem, hab, har, hbr]
    omega
  · exact ⟨0, fun a ha _ _ _ _ => (he ⟨a, ha⟩).elim⟩

theorem ordering_reroute_boundary_glue : ∀ (G : Graph) (T A B U R L X : Finset (Fin G.n)) (p q z t : Fin G.n) (f g : Fin G.n → Fin 6), let D := A ∪ T; let W := ({p,q,z,t} : Finset (Fin G.n)); let N := D \ (R ∪ L); let C := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w); let S := fun u => (D \ L).filter (fun w => Within G.graph (fun a => a ∈ D \ L ∧ (f a = 0 ∨ f a = 2 ∨ f a = 3)) u w); let N' := D \ (X ∪ L); let E := fun u => N'.filter (fun w => Within G.graph (fun a => a ∈ N') u w); let touch := fun (F F' : Finset (Fin G.n)) => ∃ a ∈ F, ∃ b ∈ F', G.graph.Adj a b; let proper := fun (F : Finset (Fin G.n)) (d : Fin G.n → Fin 6) => ∀ a ∈ F ∪ T, ∀ b ∈ F ∪ T, G.graph.Adj a b → d a ≠ d b; G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → [p,q,z,t].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → R ⊆ D → L ⊆ D \ R → R ∩ T = {p,q} → L ∩ T = {z,t} → (∀ a ∈ R, ∀ b ∈ R, Within G.graph (fun w => w ∈ R) a b) → X ⊆ D \ (L ∪ U.biUnion S) → p ∈ X → proper A f → proper B g → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 3 → (∀ w ∈ R, f w = 1 ∨ f w = 4) → (∀ w ∈ L, f w = 2 ∨ f w = 3) → (U.image C).card = 3 → g p = 1 → g q = 1 → g z = 2 → (g t = 3 ∨ (g t = 1 ∧ ∃ e, proper A e ∧ e p = 1 ∧ e q = 1 ∧ e t = 1 ∧ (∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w)))) → (∀ u ∈ U, ∀ v ∈ U, E u = E v → g u = g v) → (U.image g \ W.image g).card ≤ 2 → (∀ u ∈ U, g u = 1 → ¬ touch (E u) X) → (∀ u ∈ U, g u = 2 → ∀ a ∈ E u, ∀ b ∈ L, f b = 2 → ¬ G.graph.Adj a b) → (∀ u ∈ U, g t = 3 → g u = 3 → ∀ a ∈ E u, ∀ b ∈ L, f b = 3 → ¬ G.graph.Adj a b) → G.graph.Colorable 6 := by
  classical
  intro G T A B U R L X p q z t f g D W N C S N' E touch proper
  intro hsep hboundary hnodup hT hUW hU hInd hR hL hRT hLT hRconn hX hpX
  intro hf hg hUcol hfp hfq hfz hft hRcol hLcol hCcard hgp hgq hgz hgt
  intro _hEcol hF hmiss hban2 hban3
  obtain ⟨hWout, hroots, hCsep, hgeometry⟩ :=
    reroute_component_geometry G T A U R L X p q z t f
      hT hUW hU hR hL hRT hLT hRconn hX hpX hUcol hRcol hCcard
  have hUT : U ⊆ T := by
    intro a ha
    rw [hT]
    exact mem_union_left _ ha
  have hWT : W ⊆ T := by
    intro a ha
    rw [hT]
    exact mem_union_right _ ha
  have htCases : g t = 3 ∨ g t = 1 := hgt.imp id And.left
  have hno1 (ht : g t = 1) (u : Fin G.n) (hu : u ∈ U) : g u ≠ 1 := by
    intro hgu
    let I : Finset (Fin G.n) := {p,q,t}
    have hIW : I ⊆ W := by
      intro a ha
      simp only [I, mem_insert, mem_singleton] at ha
      rcases ha with h | h | h <;> rw [h] <;> simp [W]
    have hIT : I ⊆ T := fun _ ha => hWT (hIW ha)
    have hIcol : ∀ a ∈ I, g a = 1 := by
      intro a ha
      simp only [I, mem_insert, mem_singleton] at ha
      rcases ha with h | h | h <;> rw [h] <;> assumption
    have hIind : G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
      intro a ha b hb _ adj
      exact hg a (mem_union_right _ (hIT ha)) b (mem_union_right _ (hIT hb)) adj
        ((hIcol a ha).trans (hIcol b hb).symm)
    have hpq : p ≠ q := by intro h; rw [h] at hnodup; simp at hnodup
    have hpt : p ≠ t := by intro h; rw [h] at hnodup; simp at hnodup
    have hqt : q ≠ t := by intro h; rw [h] at hnodup; simp at hnodup
    have hIcard : I.card = 3 := by
      simp [I, Finset.card_insert_of_notMem, hpq, hpt, hqt]
    have hui : u ∈ T \ I :=
      mem_sdiff.mpr ⟨hUT hu, fun h => (Finset.disjoint_left.mp hUW) hu (hIW h)⟩
    obtain ⟨v, hv, adj⟩ :=
      TripleDominate.triple_dominates G T hInd I hIT hIcard hIind u hui
    exact hg u (mem_union_right _ (hUT hu)) v (mem_union_right _ (hIT hv)) adj
      (hgu.trans (hIcol v hv).symm)
  obtain ⟨d, hd, hdp, hdq, hdz, hdt, hkeep, hmode3⟩ :
      ∃ d : Fin G.n → Fin 6, proper A d ∧ d p = 1 ∧ d q = 1 ∧ d z = 2 ∧
        d t = g t ∧
        (∀ w ∈ D, ∀ j : Fin 6, j = 0 ∨ j = 2 ∨ j = 5 → (d w = j ↔ f w = j)) ∧
        (g t = 3 → d = f) := by
    rcases hgt with ht | ⟨ht, e, he, hep, heq, het, hchange⟩
    · exact ⟨f, hf, hfp, hfq, hfz, hft.trans ht.symm, fun _ _ _ _ => Iff.rfl, fun _ => rfl⟩
    · have hekeep : ∀ w ∈ D, ∀ j : Fin 6,
          j = 0 ∨ j = 2 ∨ j = 5 → (e w = j ↔ f w = j) := by
        intro w hw j hj
        have hfix : Equiv.swap (1 : Fin 6) 3 j = j := by
          rcases hj with h | h | h <;> rw [h] <;> decide
        rcases hchange w hw with h | h
        · rw [h]
        · rw [h]
          exact ⟨fun hh => (Equiv.swap (1 : Fin 6) 3).injective (hh.trans hfix.symm),
            fun hh => by rw [hh, hfix]⟩
      have hzD : z ∈ D := mem_union_right _ (hWT (by simp [W]))
      exact ⟨e, he, hep, heq, (hekeep z hzD 2 (Or.inr (Or.inl rfl))).mpr hfz,
        het.trans ht.symm, hekeep,
        fun h => ((by decide : (1 : Fin 6) ≠ 3) (ht.symm.trans h)).elim⟩
  have hmode1 : ∀ u ∈ U, g u = 1 → d = f := by
    intro u hu hg1
    rcases htCases with ht | ht
    · exact hmode3 ht
    · exact (hno1 ht u hu hg1).elim
  have hWcol (a : Fin 6) (ha : a ∈ W.image g) :
      a = 1 ∨ a = 2 ∨ (a = 3 ∧ g t = 3) := by
    obtain ⟨w, hw, he⟩ := mem_image.mp ha
    rw [← he]
    simp only [W, mem_insert, mem_singleton] at hw
    rcases hw with h | h | h | h
    · exact Or.inl (h ▸ hgp)
    · exact Or.inl (h ▸ hgq)
    · exact Or.inr (Or.inl (h ▸ hgz))
    · rw [h]
      exact htCases.elim (fun ht => Or.inr (Or.inr ⟨ht, ht⟩)) Or.inl
  let F := U.image g \ W.image g
  obtain ⟨r, hr⟩ := reroute_two_fresh F hF
  let k (a : Fin 6) := if a ∈ W.image g then a else if a = r then 0 else 5
  have hkW (a : Fin 6) (ha : a ∈ W.image g) : k a = a := if_pos ha
  have hkF (a : Fin 6) (ha : a ∉ W.image g) : k a = 0 ∨ k a = 5 := by
    unfold k
    rw [if_neg ha]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hmix {a b : Fin 6} (ha : a ∈ W.image g) (hb : b ∉ W.image g) : k a ≠ k b := by
    intro he
    have hn : a ≠ 0 ∧ a ≠ 5 := by
      rcases hWcol a ha with h | h | ⟨h, _⟩ <;> rw [h] <;> decide
    have hc := hkF b hb
    rw [← he, hkW a ha] at hc
    exact hc.elim hn.1 hn.2
  have hmemF {a : Fin 6} (ha : a ∈ T.image g) (hn : a ∉ W.image g) : a ∈ F := by
    obtain ⟨w, hw, he⟩ := mem_image.mp ha
    rw [hT] at hw
    exact mem_sdiff.mpr ⟨mem_image.mpr
      ⟨w, (mem_union.mp hw).resolve_right (fun h => hn (mem_image.mpr ⟨w, h, he⟩)), he⟩, hn⟩
  have hkinj (a b : Fin 6) (ha : a ∈ T.image g) (hb : b ∈ T.image g)
      (he : k a = k b) : a = b := by
    by_cases haw : a ∈ W.image g
    · by_cases hbw : b ∈ W.image g
      · simpa only [hkW a haw, hkW b hbw] using he
      · exact (hmix haw hbw he).elim
    · by_cases hbw : b ∈ W.image g
      · exact (hmix hbw haw he.symm).elim
      · by_cases har : a = r <;> by_cases hbr : b = r
        · exact har.trans hbr.symm
        · have hbad : (0 : Fin 6) = 5 := by
            simpa only [k, if_neg haw, if_neg hbw, if_pos har, if_neg hbr] using he
          exact ((by decide : (0 : Fin 6) ≠ 5) hbad).elim
        · have hbad : (5 : Fin 6) = 0 := by
            simpa only [k, if_neg haw, if_neg hbw, if_neg har, if_pos hbr] using he
          exact ((by decide : (5 : Fin 6) ≠ 0) hbad).elim
        · exact hr a (hmemF ha haw) b (hmemF hb hbw) har hbr
  have hlocal (u : Fin G.n) (hu : u ∈ U) :
      ∃ c, proper A c ∧ c u = k (g u) ∧ ∀ a ∉ C u, c a = d a := by
    refine reroute_local_prescriptions G D U R L X f d g t hd hkeep hmode3 hmode1
      hUcol hRcol hLcol hroots hgeometry hmiss hban2 hban3 u hu (k (g u)) ?_
    by_cases hw : g u ∈ W.image g
    · rw [hkW _ hw]
      rcases hWcol _ hw with h | h | ⟨h, ht⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h, h⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, ht, h⟩)))
    · exact (hkF _ hw).elim Or.inl (fun h => Or.inr (Or.inl h))
  obtain ⟨c, hc, hcU, hcfix⟩ :=
    reroute_patch_prescriptions G D U C d (fun u => k (g u)) hd
      (fun u hu => (hroots u hu).1) hCsep hlocal
  have hcT (w : Fin G.n) (hw : w ∈ T) : c w = k (g w) := by
    rw [hT] at hw
    rcases mem_union.mp hw with hu | hw
    · exact hcU w hu
    · have hfix : c w = d w := hcfix w (fun u _ hwu => hWout w hw (mem_filter.mp hwu).1)
      rw [hfix, hkW _ (mem_image.mpr ⟨w, hw, rfl⟩)]
      simp only [W, mem_insert, mem_singleton] at hw
      rcases hw with h | h | h | h
      · rw [h, hdp, hgp]
      · rw [h, hdq, hgq]
      · rw [h, hdz, hgz]
      · rw [h, hdt]
  have hside (w : Fin G.n) :
      (w ∉ B → w ∈ D) ∧ (w ∉ A → w ∈ B ∪ T) := by
    constructor
    · intro hb
      by_cases ha : w ∈ A
      · exact mem_union_left _ ha
      · exact mem_union_right _ ((hboundary w).mpr ⟨ha, hb⟩)
    · intro ha
      by_cases hb : w ∈ B
      · exact mem_union_left _ hb
      · exact mem_union_right _ ((hboundary w).mpr ⟨ha, hb⟩)
  refine Glue.partition_glue G 6 A B c g hsep ?_ ?_ ?_
  · intro a ha b hb adj
    exact hc a ((hside a).1 ha) b ((hside b).1 hb) adj
  · intro a ha b hb adj
    exact hg a ((hside a).2 ha) b ((hside b).2 hb) adj
  · intro a haA haB b hbA hbB
    have ha := (hboundary a).mpr ⟨haA, haB⟩
    have hb := (hboundary b).mpr ⟨hbA, hbB⟩
    rw [hcT a ha, hcT b hb]
    exact ⟨hkinj _ _ (mem_image.mpr ⟨a, ha, rfl⟩) (mem_image.mpr ⟨b, hb, rfl⟩), congrArg k⟩

end PaperFour.OrderingRerouteBoundaryGlue

#print axioms PaperFour.OrderingRerouteBoundaryGlue.ordering_reroute_boundary_glue
