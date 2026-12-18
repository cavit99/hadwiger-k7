import PaperFour.OrderingRerouteBoundaryGlue
import PaperFour.TripleDominate
import PaperFour.WalkNodup

namespace PaperFour.OrderingReroutedTwoComponentProfiles
open C21 C21.Graph Finset
open scoped Classical
private theorem rerouted_support_end {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {x y : V} (l : H.Walk x y) :
    y ∈ l.support.toFinset := by
  induction l with
  | nil => simp
  | @cons x v y e l ih =>
      change y ∈ (x :: l.support).toFinset
      rw [List.toFinset_cons]
      exact Finset.mem_insert_of_mem ih

private theorem rerouted_support_reach {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {x y : V} (l : H.Walk x y) :
    ∀ b ∈ l.support.toFinset,
      Within H (fun a => a ∈ l.support.toFinset) x b := by
  induction l with
  | nil =>
      intro b hb
      simp at hb
      subst b
      exact .refl (by simp)
  | @cons x v y e l ih =>
      intro b hb
      have hs : (SimpleGraph.Walk.cons e l).support.toFinset =
          insert x l.support.toFinset := by
        change (x :: l.support).toFinset = _
        exact List.toFinset_cons
      have hx : x ∈ (SimpleGraph.Walk.cons e l).support.toFinset := by simp [hs]
      rw [hs] at hb
      rcases Finset.mem_insert.mp hb with he | hb
      · subst b
        exact .refl hx
      · have hp := (ih b hb).mono (fun w hw => show
            w ∈ (SimpleGraph.Walk.cons e l).support.toFinset by
              rw [hs]
              exact Finset.mem_insert_of_mem hw)
        exact ((Within.refl hx).step e hp.start).trans hp

private theorem rerouted_erase_start {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {x y : V} (l : H.Walk x y) (hl : l.IsPath)
    (hne : x ≠ y) :
    let F := l.support.toFinset.erase x
    y ∈ F ∧ (∀ a ∈ F, ∀ b ∈ F, Within H (fun w => w ∈ F) a b) ∧
      ∃ b ∈ F, H.Adj x b := by
  cases l with
  | nil => exact (hne rfl).elim
  | @cons x v y e l =>
      have hnodup : (SimpleGraph.Walk.cons e l).support.Nodup := by
        first
        | exact hl.support_nodup
        | exact hl.nodup_support
        | exact hl.1
        | exact?
      change (x :: l.support).Nodup at hnodup
      have hn : x ∉ l.support.toFinset := by
        simpa using (List.nodup_cons.mp hnodup).1
      change y ∈ (x :: l.support).toFinset.erase x ∧
        (∀ a ∈ (x :: l.support).toFinset.erase x,
          ∀ b ∈ (x :: l.support).toFinset.erase x,
            Within H (fun w => w ∈ (x :: l.support).toFinset.erase x) a b) ∧
        ∃ b ∈ (x :: l.support).toFinset.erase x, H.Adj x b
      have he : (x :: l.support).toFinset.erase x = l.support.toFinset := by
        rw [List.toFinset_cons]
        ext w
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hw, h | h⟩
          · exact (hw h).elim
          · exact h
        · intro hw
          exact ⟨fun h => hn (h ▸ hw), Or.inr hw⟩
      rw [he]
      have hy := rerouted_support_end l
      refine ⟨hy, ?_, v, (rerouted_support_reach l y hy).start, e⟩
      intro a ha b hb
      exact (rerouted_support_reach l a ha).reverse.trans
        (rerouted_support_reach l b hb)
private theorem rerouted_end_splits {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {x y : V} (l : H.Walk x y) (hl : l.IsPath)
    (hne : x ≠ y) :
    let L := l.support.toFinset
    let conn := fun (F : Finset V) =>
      ∀ a ∈ F, ∀ b ∈ F, Within H (fun w => w ∈ F) a b
    let split := fun (J K : Finset V) =>
      J ∪ K = L ∧ Disjoint J K ∧ x ∈ J ∧ y ∈ K ∧
        conn J ∧ conn K ∧ ∃ a ∈ J, ∃ b ∈ K, H.Adj a b
    split {x} (L.erase x) ∧ split (L.erase y) {y} := by
  intro L conn split
  have hrs : l.reverse.support = l.support.reverse := by
    first
    | exact SimpleGraph.Walk.support_reverse l
    | exact SimpleGraph.Walk.reverse_support l
    | simp
  have hrpath : l.reverse.IsPath := by
    first
    | exact hl.reverse
    | have hn : l.support.Nodup := by
        first
        | exact hl.support_nodup
        | exact hl.nodup_support
        | exact hl.1
        | exact?
      have hnr : l.reverse.support.Nodup := by
        rw [hrs]
        first
        | simpa using hn
        | exact hn.reverse
        | exact List.nodup_reverse.mpr hn
      first
      | exact ⟨hnr⟩
      | exact?
  have hrL : l.reverse.support.toFinset = L := by
    rw [hrs]
    ext w
    simp [L]
  obtain ⟨hy, hcx, b, hb, hxb⟩ := rerouted_erase_start l hl hne
  have hright := rerouted_erase_start l.reverse hrpath (Ne.symm hne)
  change x ∈ l.reverse.support.toFinset.erase y ∧
    conn (l.reverse.support.toFinset.erase y) ∧
    (∃ a ∈ l.reverse.support.toFinset.erase y, H.Adj y a) at hright
  rw [hrL] at hright
  obtain ⟨hx, hcy, a, ha, hya⟩ := hright
  have hunion (v : V) (hv : v ∈ L) : {v} ∪ L.erase v = L := by
    ext w
    by_cases h : w = v
    · subst w
      simp [hv]
    · simp [h]
  have hdisj (v : V) : Disjoint ({v} : Finset V) (L.erase v) := by
    exact Finset.disjoint_left.mpr (fun _ hw he =>
      (Finset.mem_erase.mp he).1 (Finset.mem_singleton.mp hw))
  have hsingle (v : V) : conn {v} := by
    intro c hc d hd
    have hc' := Finset.mem_singleton.mp hc
    have hd' := Finset.mem_singleton.mp hd
    subst c
    subst d
    exact .refl (by simp)
  exact ⟨⟨hunion x (Finset.mem_erase.mp hx).2, hdisj x, by simp, hy,
      hsingle x, hcx, x, by simp, b, hb, hxb⟩,
    ⟨(Finset.union_comm _ _).trans (hunion y (Finset.mem_erase.mp hy).2),
      (hdisj y).symm, hx, by simp, hcy, hsingle y, a, ha, y, by simp, hya.symm⟩⟩
theorem ordering_rerouted_two_component_profiles : ∀ (G : Graph) (T A B U R X : Finset (Fin G.n)) (p q z t : Fin G.n) (l : G.graph.Walk z t) (f : Fin G.n → Fin 6), let D := A ∪ T; let W := ({p,q,z,t} : Finset (Fin G.n)); let L := l.support.toFinset; let N := D \ (R ∪ L); let C := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w); let S := fun u => (D \ L).filter (fun w => Within G.graph (fun a => a ∈ D \ L ∧ (f a = 0 ∨ f a = 2 ∨ f a = 3)) u w); let N' := D \ (X ∪ L); let E := fun u => N'.filter (fun w => Within G.graph (fun a => a ∈ N') u w); let touch := fun (F F' : Finset (Fin G.n)) => ∃ a ∈ F, ∃ b ∈ F', G.graph.Adj a b; let conn := fun (F : Finset (Fin G.n)) => ∀ a ∈ F, ∀ b ∈ F, Within G.graph (fun w => w ∈ F) a b; let proper := fun (F : Finset (Fin G.n)) (d : Fin G.n → Fin 6) => ∀ a ∈ F ∪ T, ∀ b ∈ F ∪ T, G.graph.Adj a b → d a ≠ d b; let split := fun (J K : Finset (Fin G.n)) => J ∪ K = L ∧ Disjoint J K ∧ z ∈ J ∧ t ∈ K ∧ conn J ∧ conn K ∧ touch J K; let mode := fun (g : Fin G.n → Fin 6) => g t = 3 ∨ (g t = 1 ∧ ∃ e, proper A e ∧ e p = 1 ∧ e q = 1 ∧ e t = 1 ∧ (∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w))); let pres := fun (J K : Finset (Fin G.n)) (g : Fin G.n → Fin 6) => proper B g ∧ g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ mode g ∧ (∀ u ∈ U, ∀ v ∈ U, E u = E v → g u = g v) ∧ (∀ u ∈ U, (g u = 1 → ¬ touch (E u) X) ∧ (g u = 2 → ¬ touch (E u) J) ∧ (g u = g t → ¬ touch (E u) K)); SevenColour.CriticalAt 6 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → [p,q,z,t].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → l.IsPath → R ⊆ D → L ⊆ D \ R → R ∩ T = {p,q} → L ∩ T = {z,t} → conn R → X ⊆ D \ (L ∪ U.biUnion S) → p ∈ X → proper A f → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 3 → (∀ w ∈ R, f w = 1 ∨ f w = 4) → (∀ w ∈ L, f w = 2 ∨ f w = 3) → (U.image C).card = 3 → (U.image E).card ≤ 2 → (∀ u ∈ U, ∃ J K, split J K ∧ (¬ touch (E u) J → ∀ a ∈ E u, ∀ b ∈ L, f b = 2 → ¬ G.graph.Adj a b) ∧ (¬ touch (E u) K → ∀ a ∈ E u, ∀ b ∈ L, f b = 3 → ¬ G.graph.Adj a b)) → (∀ J K, split J K → ∃ g, pres J K g) → ∃ u ∈ U, ∃ v ∈ U, E u ≠ E v ∧ (∀ w ∈ U, w ∈ E u ∨ w ∈ E v) ∧ ∃ g k, pres {z} (L.erase z) g ∧ pres (L.erase t) {t} k ∧ k t = 3 ∧ (∀ w ∈ U ∩ E u, g w = g z ∧ k w ≠ k z) ∧ (∀ w ∈ U ∩ E v, k w = k t ∧ g w ≠ g t) := by
  classical
  intro G T A B U R X p q z t l f D W L N C S N' E touch conn proper split mode pres
  intro hc hsep hT hnd hTW hUW hU hind hl hR hL hRT hLT hconn hX hpX
    hf hfU hfp hfq hfz hft hfR hfL hC hE hprotect howned
  have hncol : ¬ G.graph.Colorable 6 := by
    first
    | exact hc.1
    | exact hc.not_colorable
    | exact hc.notColorable
    | exact hc.not_colourable
    | unfold SevenColour.CriticalAt at hc
      aesop
  have hUT : U ⊆ T := by
    intro u hu
    rw [hTW]
    exact Finset.mem_union.mpr (Or.inl hu)
  have hUD : U ⊆ D := fun _ hu => Finset.mem_union.mpr (Or.inr (hUT hu))
  have hWT : ∀ w ∈ W, w ∈ T \ U := by
    intro w hw
    refine Finset.mem_sdiff.mpr ⟨?_, fun hu => Finset.disjoint_left.mp hUW hu hw⟩
    rw [hTW]
    exact Finset.mem_union.mpr (Or.inr hw)
  have hui : G.graph.IsIndepSet (↑U : Set (Fin G.n)) := by
    intro a ha b hb _ hab
    have ha' : a ∈ U := ha
    have hb' : b ∈ U := hb
    exact hf a (hUD ha') b (hUD hb') hab ((hfU a ha').trans (hfU b hb').symm)
  have hself : ∀ u ∈ U, u ∈ E u := by
    intro u hu
    have hul : u ∉ L := by
      intro huL
      have hh : u ∈ ({z,t} : Finset (Fin G.n)) := by
        rw [← hLT]
        exact Finset.mem_inter.mpr ⟨huL, hUT hu⟩
      have hw : u ∈ W := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with he | he
        · rw [he]
          simp [W]
        · rw [he]
          simp [W]
      exact Finset.disjoint_left.mp hUW hu hw
    have hudl : u ∈ D \ L := Finset.mem_sdiff.mpr ⟨hUD hu, hul⟩
    have hus : u ∈ S u :=
      Finset.mem_filter.mpr ⟨hudl, .refl ⟨hudl, Or.inl (hfU u hu)⟩⟩
    have hux : u ∉ X := by
      intro hx
      exact (Finset.mem_sdiff.mp (hX hx)).2
        (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨u, hu, hus⟩)))
    have hn : u ∈ N' := Finset.mem_sdiff.mpr ⟨hUD hu, by
      intro hm
      exact (Finset.mem_union.mp hm).elim hux hul⟩
    exact Finset.mem_filter.mpr ⟨hn, .refl hn⟩
  have hecomp {u w : Fin G.n} (hw : w ∈ E u) : E w = E u := by
    have hp : Within G.graph (fun a => a ∈ N') u w := (Finset.mem_filter.mp hw).2
    ext a
    simp only [E, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, hp.trans h.2⟩, fun h => ⟨h.1, hp.reverse.trans h.2⟩⟩
  have two {u v w : Fin G.n} (hu : u ∈ U) (hv : v ∈ U) (hw : w ∈ U)
      (hne : E u ≠ E v) : E w = E u ∨ E w = E v := by
    by_cases hwu : E w = E u
    · exact Or.inl hwu
    by_cases hwv : E w = E v
    · exact Or.inr hwv
    exfalso
    have hs : ({E u, E v, E w} : Finset (Finset (Fin G.n))) ⊆ U.image E := by
      intro F hF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with h | h | h
      · rw [h]
        exact Finset.mem_image_of_mem E hu
      · rw [h]
        exact Finset.mem_image_of_mem E hv
      · rw [h]
        exact Finset.mem_image_of_mem E hw
    have h₁ : E u ∉ ({E v, E w} : Finset (Finset (Fin G.n))) := by
      simp [hne, Ne.symm hwu]
    have h₂ : E v ∉ ({E w} : Finset (Finset (Fin G.n))) := by
      simpa using Ne.symm hwv
    have hh := Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂,
      Finset.card_singleton] at hh
    omega
  let hit (i : Fin 6) (u : Fin G.n) :=
    ∃ a ∈ E u, ∃ b ∈ L, f b = i ∧ G.graph.Adj a b
  have bad {J K g} (hg : pres J K g) :
      ∃ u ∈ U, (g u = 2 ∧ hit 2 u) ∨ (g t = 3 ∧ g u = 3 ∧ hit 3 u) := by
    rcases hg with ⟨hproper, hgp, hgq, hgz, hmode, hsame, havoid⟩
    let d (F : Finset (Fin G.n)) : Fin 6 :=
      if h : ∃ u ∈ U, E u = F then g (Classical.choose h) else 0
    have hd (u) (hu : u ∈ U) : d (E u) = g u := by
      have he : ∃ v ∈ U, E v = E u := ⟨u, hu, rfl⟩
      simp only [d, dif_pos he]
      exact hsame _ (Classical.choose_spec he).1 u hu (Classical.choose_spec he).2
    have hs : U.image g ⊆ (U.image E).image d := by
      intro c h
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨E u, Finset.mem_image_of_mem E hu, hd u hu⟩
    have hcard : (U.image g \ W.image g).card ≤ 2 :=
      calc
        _ ≤ (U.image g).card := Finset.card_le_card (fun _ h => (Finset.mem_sdiff.mp h).1)
        _ ≤ ((U.image E).image d).card := Finset.card_le_card hs
        _ ≤ (U.image E).card := Finset.card_image_le
        _ ≤ 2 := hE
    by_contra h
    apply hncol
    refine OrderingRerouteBoundaryGlue.ordering_reroute_boundary_glue
      G T A B U R L X p q z t f g hsep hT hnd hTW hUW hU hind hR hL hRT hLT
      hconn hX hpX hf hproper hfU hfp hfq hfz hft hfR hfL hC hgp hgq hgz hmode
      hsame hcard (fun u hu => (havoid u hu).1) ?_ ?_
    · intro u hu hgu a ha b hb hfb hab
      exact h ⟨u, hu, Or.inl ⟨hgu, a, ha, b, hb, hfb, hab⟩⟩
    · intro u hu hgt hgu a ha b hb hfb hab
      exact h ⟨u, hu, Or.inr ⟨hgt, hgu, a, ha, b, hb, hfb, hab⟩⟩
  have hzt : z ≠ t := by
    have hh := (List.nodup_cons.mp (List.nodup_cons.mp
      (List.nodup_cons.mp hnd).2).2).1
    simpa using hh
  have hsplits : split {z} (L.erase z) ∧ split (L.erase t) {t} :=
    rerouted_end_splits l hl hzt
  obtain ⟨g, hg⟩ := howned _ _ hsplits.1
  obtain ⟨k, hk⟩ := howned _ _ hsplits.2
  have away {a b : Fin G.n} {i j : Fin 6} (hb : f b = i) (ha : f a = j)
      (hne : i ≠ j) : b ≠ a := by
    intro h
    exact hne (hb.symm.trans ((congrArg f h).trans ha))
  have h23 : (2 : Fin 6) ≠ 3 := by decide
  have h32 : (3 : Fin 6) ≠ 2 := Ne.symm h23
  obtain ⟨u, hu, hgu, hu2⟩ : ∃ u ∈ U, g u = 2 ∧ hit 2 u := by
    obtain ⟨u, hu, hh | ⟨hgt, hgu, a, ha, b, hb, hfb, hab⟩⟩ := bad hg
    · exact ⟨u, hu, hh⟩
    · exact ((hg.2.2.2.2.2.2 u hu).2.2 (hgu.trans hgt.symm)
        ⟨a, ha, b, Finset.mem_erase.mpr ⟨away hfb hfz h32, hb⟩, hab⟩).elim
  obtain ⟨v, hv, hkt, hkv, hv3⟩ : ∃ v ∈ U, k t = 3 ∧ k v = 3 ∧ hit 3 v := by
    obtain ⟨v, hv, ⟨hkv, a, ha, b, hb, hfb, hab⟩ | hh⟩ := bad hk
    · exact ((hk.2.2.2.2.2.2 v hv).2.1 hkv
        ⟨a, ha, b, Finset.mem_erase.mpr ⟨away hfb hft h23, hb⟩, hab⟩).elim
    · exact ⟨v, hv, hh⟩
  have hmissz := (hg.2.2.2.2.2.2 u hu).2.1 hgu
  have hmisst := (hk.2.2.2.2.2.2 v hv).2.2 (hkv.trans hkt.symm)
  have huv : E u ≠ E v := by
    intro huv
    obtain ⟨uz, huz, hzad⟩ := TripleDominate.triple_dominates G T hind U hUT hU hui z
      (hWT z (by simp [W]))
    obtain ⟨ut, hut, htad⟩ := TripleDominate.triple_dominates G T hind U hUT hU hui t
      (hWT t (by simp [W]))
    have hzu : E u ≠ E uz := by
      intro he
      exact hmissz ⟨uz, by rw [he]; exact hself uz huz, z, by simp, hzad.symm⟩
    have htu : E u ≠ E ut := by
      intro he
      exact hmisst ⟨ut, by rw [← huv, he]; exact hself ut hut, t, by simp, htad.symm⟩
    obtain ⟨J, K, hs, hp₂, hp₃⟩ := hprotect u hu
    obtain ⟨d, hd⟩ := howned J K hs
    obtain ⟨w, hw, ⟨hdw, a, ha, b, hb, hfb, hab⟩ |
      ⟨hdt, hdw, a, ha, b, hb, hfb, hab⟩⟩ := bad hd
    · have hm := (hd.2.2.2.2.2.2 w hw).2.1 hdw
      rcases two hu huz hw hzu with he | he
      · rw [he] at hm ha
        exact hp₂ hm a ha b hb hfb hab
      · exact hm ⟨uz, by rw [he]; exact hself uz huz, z, hs.2.2.1, hzad.symm⟩
    · have hm := (hd.2.2.2.2.2.2 w hw).2.2 (hdw.trans hdt.symm)
      rcases two hu hut hw htu with he | he
      · rw [he] at hm ha
        exact hp₃ hm a ha b hb hfb hab
      · exact hm ⟨ut, by rw [he]; exact hself ut hut, t, hs.2.2.2.1, htad.symm⟩
  refine ⟨u, hu, v, hv, huv, ?_, g, k, hg, hk, hkt, ?_, ?_⟩
  · intro w hw
    rcases two hu hv hw huv with he | he
    · left
      rw [← he]
      exact hself w hw
    · right
      rw [← he]
      exact hself w hw
  · intro w hw
    obtain ⟨hwU, hwE⟩ := Finset.mem_inter.mp hw
    have he := hecomp hwE
    refine ⟨(hg.2.2.2.2.2.1 w hwU u hu he).trans
      (hgu.trans hg.2.2.2.1.symm), ?_⟩
    intro hwk
    obtain ⟨a, ha, b, hb, hfb, hab⟩ := hu2
    exact (hk.2.2.2.2.2.2 w hwU).2.1 (hwk.trans hk.2.2.2.1)
      ⟨a, by rw [he]; exact ha, b, Finset.mem_erase.mpr ⟨away hfb hft h23, hb⟩, hab⟩
  · intro w hw
    obtain ⟨hwU, hwE⟩ := Finset.mem_inter.mp hw
    have he := hecomp hwE
    refine ⟨(hk.2.2.2.2.2.1 w hwU v hv he).trans (hkv.trans hkt.symm), ?_⟩
    intro hwg
    obtain ⟨a, ha, b, hb, hfb, hab⟩ := hv3
    exact (hg.2.2.2.2.2.2 w hwU).2.2 hwg
      ⟨a, by rw [he]; exact ha, b, Finset.mem_erase.mpr ⟨away hfb hfz h32, hb⟩, hab⟩

end PaperFour.OrderingReroutedTwoComponentProfiles

#print axioms PaperFour.OrderingReroutedTwoComponentProfiles.ordering_rerouted_two_component_profiles
