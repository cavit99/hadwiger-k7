import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.Glue
import PaperFour.IntervalPerm
import PaperFour.TripleDominate

namespace PaperFour.UniqueNeighbourFinishFromPrescriptions
open C21 C21.Graph Finset
open scoped Classical
private theorem unf_match {V : Type*} {T U : Finset V}
    {p q x y : V} {d g : V → Fin 6}
    (hc : ∀ a ∈ T, a ∈ U ∨ a = p ∨ a = q ∨ a = x ∨ a = y)
    (hdpq : d p = d q) (hgpq : g p = g q)
    (hdyp : d y ≠ d p) (hgyp : g y ≠ g p)
    (hdyx : d y ≠ d x) (hgyx : g y ≠ g x)
    (hpx : d p = d x ↔ g p = g x)
    (hu : ∀ a ∈ U, ∀ b ∈ U, d a = d b ↔ g a = g b)
    (hd : ∀ a ∈ U, ∀ b ∈ T, b ∉ U → d a ≠ d b)
    (hg : ∀ a ∈ U, ∀ b ∈ T, b ∉ U → g a ≠ g b) :
    ∀ a ∈ T, ∀ b ∈ T, d a = d b ↔ g a = g b := by
  have hw (a b : V) (ha : a = p ∨ a = q ∨ a = x ∨ a = y)
      (hb : b = p ∨ b = q ∨ b = x ∨ b = y) :
      d a = d b ↔ g a = g b := by
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      simp_all [eq_comm]
  intro a ha b hb
  by_cases hau : a ∈ U
  · by_cases hbu : b ∈ U
    · exact hu a hau b hbu
    · simp [hd a hau b hb hbu, hg a hau b hb hbu]
  · by_cases hbu : b ∈ U
    · simpa only [eq_comm] using
        (show d b = d a ↔ g b = g a by
          simp [hd b hbu a ha hau, hg b hbu a ha hau])
    · exact hw a b ((hc a ha).resolve_left hau) ((hc b hb).resolve_left hbu)

private theorem unf_flexible (G : Graph) (D N U : Finset (Fin G.n))
    (f d : Fin G.n → Fin 6) :
    let S : Finset (Fin 6) := {0, 4, 5}
    let H := fun v => v ∈ D ∧ f v ∈ S
    U ⊆ D →
    U.card = 3 →
    (∀ u ∈ U, f u = 0) →
    (∀ v ∈ D, (d v ∈ S ↔ f v ∈ S) ∧ (f v ∈ S → d v = f v)) →
    (∀ v ∈ D, d v ∈ ({0, 5} : Finset (Fin 6)) → v ∈ N) →
    (∀ a ∈ U, ∀ b ∈ U, Within G.graph (fun v => v ∈ N) a b → a = b) →
    (∀ a ∈ U, ¬ ∀ b ∈ U, Within G.graph H a b) →
    (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → d a ≠ d b) →
    ∃ k : Fin G.n → Fin 6,
      (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → k a ≠ k b) ∧
      (∀ v ∈ D, d v ∉ S → k v = d v) ∧
      (∀ u ∈ U, k u ∈ S) ∧ Set.InjOn k (↑U : Set (Fin G.n)) := by
  dsimp only
  intro hUD hcard hf hd hN hres hsmall hproper
  let S : Finset (Fin 6) := {0, 4, 5}
  let Q : Finset (Fin 6) := {0, 5}
  let H := fun v => v ∈ D ∧ f v ∈ S
  let P := fun v => U.filter (fun w => Within G.graph H v w)
  obtain ⟨o, ho⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
  have hsub (v) : P v ⊆ U := fun _ hw => (mem_filter.mp hw).1
  have hle (v) : (P v).card ≤ 2 := by
    have hm : ∃ w ∈ U, ¬ Within G.graph H v w := by
      by_contra! h
      exact hsmall o ho (fun w hw => (h o ho).reverse.trans (h w hw))
    obtain ⟨w, hw, hn⟩ := hm
    have hh : P v ⊆ U.erase w := by
      intro z hz
      obtain ⟨hzu, hp⟩ := mem_filter.mp hz
      exact mem_erase.mpr ⟨fun e => hn (e ▸ hp), hzu⟩
    have hc := card_le_card hh
    rwa [card_erase_of_mem hw, hcard] at hc
  have hed (a b) (ha : H a) (hb : H b) (hab : G.graph.Adj a b) :
      P a = P b := by
    ext w
    simp only [P, mem_filter]
    constructor
    · rintro ⟨hw, hp⟩
      exact ⟨hw, ((Within.refl hb).step hab.symm ha).trans hp⟩
    · rintro ⟨hw, hp⟩
      exact ⟨hw, ((Within.refl ha).step hab hb).trans hp⟩
  let eu : ↥U ≃ Fin 3 := Fintype.equivFinOfCardEq (by simpa using hcard)
  let enc (i : Fin 3) : Fin 6 := if i = 0 then 0 else if i = 1 then 4 else 5
  have henc : ∀ i j : Fin 3, enc i = enc j → i = j := by
    dsimp [enc]
    decide
  have hencS : ∀ i : Fin 3, enc i ∈ S := by
    dsimp [enc, S]
    decide
  let t (w : Fin G.n) : Fin 6 := if hw : w ∈ U then enc (eu ⟨w, hw⟩) else 0
  have ht (w) : t w ∈ S := by
    by_cases hw : w ∈ U
    · simpa only [t, dite_eq_left hw] using hencS (eu ⟨w, hw⟩)
    · simp [t, hw, S]
  have htinj (a) (ha : a ∈ U) (b) (hb : b ∈ U) (hab : t a = t b) : a = b := by
    have hh : enc (eu ⟨a, ha⟩) = enc (eu ⟨b, hb⟩) := by
      simpa only [t, dite_eq_left ha, dite_eq_left hb] using hab
    exact congrArg Subtype.val (eu.injective (henc _ _ hh))
  have horder (i : Fin 6) (hi : i ∈ S) : i = 4 ∨ i = 0 ∨ i = 5 := by
    simp only [S, mem_insert, mem_singleton] at hi
    exact hi.elim (fun h => Or.inr (Or.inl h))
      (fun h => h.elim Or.inl (fun e => Or.inr (Or.inr e)))
  have hfix (σ : Equiv.Perm (Fin 6))
      (hσ : ∀ i, i ≠ 4 → i ≠ 0 → i ≠ 5 → σ i = i) :
      ∀ i, i ∉ S → σ i = i := by
    intro i hi
    apply hσ
    · intro h; exact hi (by simp [S, h])
    · intro h; exact hi (by simp [S, h])
    · intro h; exact hi (by simp [S, h])
  have hex (J : Finset (Fin G.n)) :
      ∃ (a : Fin G.n) (σ : Equiv.Perm (Fin 6)), (∀ i, i ∉ S → σ i = i) ∧
        (J ⊆ U ∧ J.card ≤ 2 →
          (J.Nonempty → a ∈ J) ∧ ∀ w ∈ J, σ (if w = a then 5 else 0) = t w) := by
    by_cases hj : J ⊆ U ∧ J.card ≤ 2
    · by_cases hn : J.Nonempty
      · obtain ⟨a, ha⟩ := hn
        by_cases hbex : (J.erase a).Nonempty
        · obtain ⟨b, hb⟩ := hbex
          have hba := (mem_erase.mp hb).1
          have htb : t b ≠ t a :=
            fun eq => hba (htinj b (hj.1 (mem_erase.mp hb).2) a (hj.1 ha) eq)
          obtain ⟨σ, h0, h5, hs⟩ :=
            IntervalPerm.interval_perm 4 0 5 (t b) (t a)
              (by decide) (by decide) (by decide)
              (by simpa using horder (t b) (ht b))
              (by simpa using horder (t a) (ht a)) htb
          refine ⟨a, σ, hfix σ hs, fun _ => ⟨fun _ => ha, ?_⟩⟩
          intro w hw
          by_cases hwa : w = a
          · simpa [hwa] using h5
          · have hl : (J.erase a).card ≤ 1 := by
              rw [card_erase_of_mem ha]
              have := hj.2
              omega
            have hw' : w ∈ J.erase a := mem_erase.mpr ⟨hwa, hw⟩
            have hwb : w = b := Finset.card_le_one.mp hl w hw' b hb
            simpa only [ite_eq_right hwa] using h0.trans (congrArg t hwb.symm)
        · let j : Fin 6 := if t a = 0 then 4 else 0
          have hj' : j ∈ S ∧ j ≠ t a := by
            by_cases he : t a = 0
            · simp [j, he, S]
            · exact ⟨by simp [j, he, S], by simpa only [j, ite_eq_right he] using Ne.symm he⟩
          obtain ⟨σ, _, h5, hs⟩ :=
            IntervalPerm.interval_perm 4 0 5 j (t a)
              (by decide) (by decide) (by decide)
              (by simpa using horder j hj'.1)
              (by simpa using horder (t a) (ht a)) hj'.2
          refine ⟨a, σ, hfix σ hs, fun _ => ⟨fun _ => ha, ?_⟩⟩
          intro w hw
          have hwa : w = a := by
            by_contra h
            exact hbex ⟨w, mem_erase.mpr ⟨h, hw⟩⟩
          simpa [hwa] using h5
      · exact ⟨o, Equiv.refl _, fun _ _ => rfl,
          fun _ => ⟨fun h => (hn h).elim, fun w hw => (hn ⟨w, hw⟩).elim⟩⟩
    · exact ⟨o, Equiv.refl _, fun _ _ => rfl, fun h => (hj h).elim⟩
  choose a σ hσfix hσ using hex
  have hσS (J : Finset (Fin G.n)) (i : Fin 6) : σ J i ∈ S ↔ i ∈ S := by
    by_cases hi : i ∈ S
    · refine ⟨fun _ => hi, fun _ => ?_⟩
      by_contra hn
      have e : σ J i = i := (σ J).injective (hσfix J (σ J i) hn)
      exact hn (e.symm ▸ hi)
    · simp only [hσfix J i hi]
  let J := fun v => Within G.graph (fun w => w ∈ N) (a (P v)) v
  let sw := Equiv.swap (0 : Fin 6) 5
  have hsw : ∀ i : Fin 6, (sw i ∈ Q ↔ i ∈ Q) ∧ (sw i ∈ S ↔ i ∈ S) ∧
      (i ∉ Q → sw i = i) := by
    dsimp [sw, Q, S]
    decide
  let m (v : Fin G.n) := if J v then sw (d v) else d v
  have hmQ (v) : m v ∈ Q ↔ d v ∈ Q := by
    by_cases h : J v
    · simpa only [m, ite_eq_left h] using (hsw (d v)).1
    · simp only [m, ite_eq_right h]
  have hmS (v) : m v ∈ S ↔ d v ∈ S := by
    by_cases h : J v
    · simpa only [m, ite_eq_left h] using (hsw (d v)).2.1
    · simp only [m, ite_eq_right h]
  have hmfix (v) (hv : d v ∉ Q) : m v = d v := by
    simp only [m, (hsw (d v)).2.2 hv, ite_self]
  have hQS : ∀ i : Fin 6, i ∈ Q → i ∈ S := by
    dsimp [Q, S]
    decide
  have hmproper (v) (hv : v ∈ D) (w) (hw : w ∈ D) (e : G.graph.Adj v w) :
      m v ≠ m w := by
    have hn := hproper v hv w hw e
    by_cases hqv : d v ∈ Q <;> by_cases hqw : d w ∈ Q
    · have ep := hed v w ⟨hv, (hd v hv).1.mp (hQS _ hqv)⟩
        ⟨hw, (hd w hw).1.mp (hQS _ hqw)⟩ e
      have hj : J v ↔ J w := by
        change Within G.graph (fun z => z ∈ N) (a (P v)) v ↔
          Within G.graph (fun z => z ∈ N) (a (P w)) w
        rw [ep]
        exact ⟨fun h => h.step e (hN w hw hqw), fun h => h.step e.symm (hN v hv hqv)⟩
      by_cases h : J v
      · simpa only [m, ite_eq_left h, ite_eq_left (hj.mp h)] using
          (show sw (d v) ≠ sw (d w) from fun eq => hn (sw.injective eq))
      · have h' : ¬ J w := fun hw' => h (hj.mpr hw')
        simpa only [m, ite_eq_right h, ite_eq_right h'] using hn
    · exact fun eq => hqw ((hmQ w).mp (eq ▸ (hmQ v).mpr hqv))
    · exact fun eq => hqv ((hmQ v).mp (eq.symm ▸ (hmQ w).mpr hqw))
    · simpa only [hmfix v hqv, hmfix w hqw] using hn
  let k (v : Fin G.n) := σ (P v) (m v)
  have hkS (v) : k v ∈ S ↔ d v ∈ S := (hσS _ _).trans (hmS v)
  have hkfix (v) (hv : d v ∉ S) : k v = d v := by
    have he := hmfix v (fun h => hv (hQS _ h))
    simpa only [k, he] using hσfix (P v) (d v) hv
  have hku (w) (hw : w ∈ U) : k w = t w := by
    have hwd := hUD hw
    have hfS : f w ∈ S := by simp [S, hf w hw]
    have hd0 := ((hd w hwd).2 hfS).trans (hf w hw)
    have hPw : w ∈ P w := mem_filter.mpr ⟨hw, .refl ⟨hwd, hfS⟩⟩
    obtain ⟨ha, hs⟩ := hσ (P w) ⟨hsub w, hle w⟩
    have hau := hsub w (ha ⟨w, hPw⟩)
    have hmn : m w = if w = a (P w) then 5 else 0 := by
      by_cases eq : w = a (P w)
      · have hn : w ∈ N := hN w hwd (by simp [hd0])
        have hj : J w := by
          change Within G.graph (fun z => z ∈ N) (a (P w)) w
          rw [← eq]
          exact .refl hn
        simpa only [m, ite_eq_left hj, ite_eq_left eq, hd0] using
          (show sw 0 = 5 by decide)
      · have hj : ¬ J w := fun h => eq (hres _ hau w hw h).symm
        simp only [m, ite_eq_right hj, ite_eq_right eq, hd0]
    exact (congrArg (σ (P w)) hmn).trans (hs w hPw)
  refine ⟨k, ?_, fun v _ => hkfix v, fun w hw => (hku w hw).symm ▸ ht w, ?_⟩
  · intro v hv w hw e
    by_cases hvs : d v ∈ S <;> by_cases hws : d w ∈ S
    · have ep := hed v w ⟨hv, (hd v hv).1.mp hvs⟩ ⟨hw, (hd w hw).1.mp hws⟩ e
      intro eq
      change σ (P v) (m v) = σ (P w) (m w) at eq
      rw [ep] at eq
      exact hmproper v hv w hw e ((σ (P w)).injective eq)
    · exact fun eq => hws ((hkS w).mp (eq ▸ (hkS v).mpr hvs))
    · exact fun eq => hvs ((hkS v).mp (eq.symm ▸ (hkS w).mpr hws))
    · simpa only [hkfix v hvs, hkfix w hws] using hproper v hv w hw e
  · intro v hv w hw he
    exact htinj v hv w hw ((hku v hv).symm.trans (he.trans (hku w hw)))
theorem unique_neighbour_finish_from_prescriptions : ∀ (G : Graph) (T A B U C R : Finset (Fin G.n)) (p q x y : Fin G.n) (f e g : Fin G.n → Fin 6), let D := A ∪ T; let W := ({p,q,x,y} : Finset (Fin G.n)); let N := D \ (C ∪ R ∪ {x}); let K := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w); let conn := fun (S : Finset (Fin G.n)) => ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b; let proper := fun (E : Finset (Fin G.n)) (d : Fin G.n → Fin 6) => ∀ a ∈ E ∪ T, ∀ b ∈ E ∪ T, G.graph.Adj a b → d a ≠ d b; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ v, v ∈ T ↔ v ∉ A ∧ v ∉ B) → A.Nonempty → [p,q,x,y].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → C ∪ R ⊆ D → Disjoint C R → C ∩ T = {p,q} → R ∩ T = {y} → conn C → conn R → (∃ a ∈ C, ∃ b ∈ R, G.graph.Adj a b) → G.graph.Adj x y → proper A f → proper A e → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f x = 1 → f y = 2 → e p = 1 → e q = 1 → e x = 3 → e y = 2 → (∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w)) → (∀ w ∈ C, f w = 1 ∨ f w = 3) → (∀ w ∈ R, f w = 2 ∨ f w = 3) → (U.image K).card = 3 → proper B g → g p = g q → g y ≠ g p → g y ≠ g x → Set.InjOn g (↑U : Set (Fin G.n)) → Disjoint (U.image g) (W.image g) → False := by
  intro G T A B U C R p q x y f e g
  dsimp only
  intro hcrit hsep hT hA hnod hpart hUW hcard hind hCR hdis hC hR hc hr hcontact
    hxy hf he hfU hfp hfq hfx hfy hep heq hex hey hchange hfC hfR hK
    hg hgpq hgyp hgyx hginj hgdis
  let D := A ∪ T
  let W : Finset (Fin G.n) := {p, q, x, y}
  let N := D \ (C ∪ R ∪ {x})
  let K := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w)
  let S : Finset (Fin 6) := {0, 4, 5}
  let H := fun v => v ∈ D ∧ f v ∈ S
  have hUT : U ⊆ T := fun a ha => hpart.symm ▸ mem_union.mpr (Or.inl ha)
  have hWT : W ⊆ T := fun a ha => hpart.symm ▸ mem_union.mpr (Or.inr ha)
  have hUD : U ⊆ D := fun a ha => mem_union.mpr (Or.inr (hUT ha))
  have hpT : p ∈ T := hWT (by simp [W])
  have hqT : q ∈ T := hWT (by simp [W])
  have hxT : x ∈ T := hWT (by simp [W])
  have hyT : y ∈ T := hWT (by simp [W])
  have hcases : ∀ a ∈ T, a ∈ U ∨ a = p ∨ a = q ∨ a = x ∨ a = y := by
    intro a ha
    have hm : a ∈ U ∪ W := hpart ▸ ha
    simpa only [W, mem_union, mem_insert, mem_singleton] using hm
  have hnotU (a) (ha : a ∈ W) : a ∉ U :=
    fun hu => Finset.disjoint_left.mp hUW hu ha
  have hpx : p ≠ x := by intro h; subst x; simp at hnod
  have hpy : p ≠ y := by intro h; subst y; simp at hnod
  have hqx : q ≠ x := by intro h; subst x; simp at hnod
  have hxyne : x ≠ y := by intro h; subst y; simp at hnod
  have hAB := Finset.disjoint_left.mp hsep.1
  have hD (v) : v ∈ D ↔ v ∉ B := by
    change v ∈ A ∪ T ↔ v ∉ B
    rw [mem_union, hT v]
    constructor
    · rintro (ha | ⟨_, hb⟩)
      · exact fun hb => hAB ha hb
      · exact hb
    · intro hb
      by_cases ha : v ∈ A
      · exact Or.inl ha
      · exact Or.inr ⟨ha, hb⟩
  have hBT (v) : v ∈ B ∪ T ↔ v ∉ A := by
    rw [mem_union, hT v]
    constructor
    · rintro (hb | ⟨ha, _⟩)
      · exact fun ha => hAB ha hb
      · exact ha
    · intro ha
      by_cases hb : v ∈ B
      · exact Or.inl hb
      · exact Or.inr ⟨ha, hb⟩
  have hglue (d k : Fin G.n → Fin 6)
      (hd : ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → d a ≠ d b)
      (hk : ∀ a ∈ B ∪ T, ∀ b ∈ B ∪ T, G.graph.Adj a b → k a ≠ k b)
      (hm : ∀ a ∈ T, ∀ b ∈ T, d a = d b ↔ k a = k b) : False := by
    have hh := Glue.partition_glue G 6 A B d k hsep
      (fun a ha b hb => hd a ((hD a).mpr ha) b ((hD b).mpr hb))
      (fun a ha b hb => hk a ((hBT a).mpr ha) b ((hBT b).mpr hb))
      (fun a ha hb b hb' hc' => hm a ((hT a).mpr ⟨ha, hb⟩) b ((hT b).mpr ⟨hb', hc'⟩))
    first
    | exact hcrit.1 hh
    | exact hcrit.2 hh
    | cases hcrit <;> contradiction
    | unfold SevenColour.CriticalAt at hcrit
      tauto
  have hswap : ∀ i : Fin 6,
      (Equiv.swap (1 : Fin 6) 3 i ∈ S ↔ i ∈ S) ∧
      (i ∈ S → Equiv.swap (1 : Fin 6) 3 i = i) := by
    dsimp [S]
    decide
  have h1 : (1 : Fin 6) ∉ S := by dsimp [S]; decide
  have h2 : (2 : Fin 6) ∉ S := by dsimp [S]; decide
  have h3 : (3 : Fin 6) ∉ S := by dsimp [S]; decide
  let d (P : Prop) := if P then f else e
  have hdprop (P : Prop) : ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → d P a ≠ d P b := by
    by_cases h : P
    · simpa only [d, ite_eq_left h] using hf
    · simpa only [d, ite_eq_right h] using he
  have hdpal (P : Prop) (v) (hv : v ∈ D) :
      (d P v ∈ S ↔ f v ∈ S) ∧ (f v ∈ S → d P v = f v) := by
    by_cases h : P
    · simp [d, h]
    · rcases hchange v hv with eq | eq
      · simp [d, h, eq]
      · simpa only [d, ite_eq_right h, eq] using hswap (f v)
  have hdU (P : Prop) (u) (hu : u ∈ U) : d P u = 0 :=
    ((hdpal P u (hUD hu)).2 (by simp [S, hfU u hu])).trans (hfU u hu)
  have hdW (P : Prop) : d P p = 1 ∧ d P q = 1 ∧ d P y = 2 ∧
      d P x = (if P then 1 else 3) := by
    by_cases h : P <;> simp [d, h, hfp, hfq, hfx, hfy, hep, heq, hex, hey]
  have hdpx (P : Prop) : d P p = d P x ↔ P := by
    obtain ⟨hp, _, _, hx⟩ := hdW P
    rw [hp, hx]
    by_cases h : P <;> simp [h]
  have hdyx (P : Prop) : d P y ≠ d P x := by
    obtain ⟨_, _, hy, hx⟩ := hdW P
    rw [hy, hx]
    by_cases h : P
    · rw [ite_eq_left h]
      decide
    · rw [ite_eq_right h]
      decide
  have hdout (P : Prop) (w) (hw : w ∈ W) : d P w ∉ S := by
    obtain ⟨hp, hq, hy, hx⟩ := hdW P
    simp only [W, mem_insert, mem_singleton] at hw
    rcases hw with eq | eq | eq | eq
    · exact fun h => h1 (((congrArg (d P) eq).trans hp) ▸ h)
    · exact fun h => h1 (((congrArg (d P) eq).trans hq) ▸ h)
    · rw [eq, hx]
      by_cases h : P
      · simpa only [ite_eq_left h] using h1
      · simpa only [ite_eq_right h] using h3
    · exact fun h => h2 (((congrArg (d P) eq).trans hy) ▸ h)
  have hfout (w) (hw : w ∈ W) : f w ∉ S := by
    simpa [d] using hdout True w hw
  have hindU : G.graph.IsIndepSet (↑U : Set (Fin G.n)) := by
    intro a ha b hb _ hab
    exact hf a (hUD ha) b (hUD hb) hab ((hfU a ha).trans (hfU b hb).symm)
  have hdom := TripleDominate.triple_dominates G T hind U hUT hcard hindU
  by_cases hbig : ∃ o ∈ U, ∀ w ∈ U, Within G.graph H o w
  · obtain ⟨o, ho, hall⟩ := hbig
    let L := Finset.univ.filter (fun w => Within G.graph H o w)
    have hL (w) : w ∈ L ↔ Within G.graph H o w := by simp [L]
    have hUL (w) (hw : w ∈ U) : w ∈ L := (hL w).mpr (hall w hw)
    have hLH (w) (hw : w ∈ L) : H w := ((hL w).mp hw).finish
    have hLT (w) (hw : w ∈ L) (ht : w ∈ T) : w ∈ U := by
      have hm : w ∈ U ∪ W := hpart ▸ ht
      exact (mem_union.mp hm).resolve_right (fun h => hfout w h (hLH w hw).2)
    have hLpath {w} (hw : Within G.graph H o w) :
        Within G.graph (fun v => v ∈ L) o w := by
      induction hw with
      | refl h => exact .refl ((hL o).mpr (.refl h))
      | step path adj hz ih => exact .step ih adj ((hL _).mpr (.step path adj hz))
    have hpC : p ∈ C := by
      have h : p ∈ C ∩ T := by rw [hC]; simp
      exact (mem_inter.mp h).1
    have hqC : q ∈ C := by
      have h : q ∈ C ∩ T := by rw [hC]; simp
      exact (mem_inter.mp h).1
    have hyR : y ∈ R := by
      have h : y ∈ R ∩ T := by rw [hR]; simp
      exact (mem_inter.mp h).1
    have hxC : x ∉ C := by
      intro h
      have ht : x ∈ C ∩ T := mem_inter.mpr ⟨h, hxT⟩
      rw [hC] at ht
      simp [hpx.symm, hqx.symm] at ht
    have hxR : x ∉ R := by
      intro h
      have ht : x ∈ R ∩ T := mem_inter.mpr ⟨h, hxT⟩
      rw [hR] at ht
      simp [hxyne] at ht
    have hxL : x ∉ L := fun h => hfout x (by simp [W]) (hLH x h).2
    have hlc : Disjoint L C := by
      refine Finset.disjoint_left.mpr (fun w hwL hwC => ?_)
      have hs := (hLH w hwL).2
      rcases hfC w hwC with eq | eq
      · exact h1 (eq ▸ hs)
      · exact h3 (eq ▸ hs)
    have hlr : Disjoint L R := by
      refine Finset.disjoint_left.mpr (fun w hwL hwR => ?_)
      have hs := (hLH w hwL).2
      rcases hfR w hwR with eq | eq
      · exact h2 (eq ▸ hs)
      · exact h3 (eq ▸ hs)
    have hsx (J : Finset (Fin G.n)) (hn : x ∉ J) :
        Disjoint J ({x} : Finset (Fin G.n)) := by
      refine Finset.disjoint_left.mpr (fun w hw heq => ?_)
      exact hn ((mem_singleton.mp heq) ▸ hw)
    let roots : Finset (Fin G.n) := {o, p, y, x}
    let r (w : Fin G.n) := if w ∈ L then o else if w ∈ C then p else if w ∈ R then y else x
    let M (i : Fin G.n) := if i = o then L else if i = p then C else if i = y then R else {x}
    have hop : o ≠ p := fun h => hnotU p (by simp [W]) (h ▸ ho)
    have hoy : o ≠ y := fun h => hnotU y (by simp [W]) (h ▸ ho)
    have hox : o ≠ x := fun h => hnotU x (by simp [W]) (h ▸ ho)
    have hMo : M o = L := by simp [M]
    have hMp : M p = C := by simp [M, hop.symm]
    have hMy : M y = R := by simp [M, hoy.symm, hpy.symm]
    have hMx : M x = {x} := by simp [M, hox.symm, hpx.symm, hxyne]
    have hro (w) (hw : w ∈ L) : r w = o := by simp [r, hw]
    have hrp (w) (hw : w ∈ C) : r w = p := by
      simp [r, hw, show w ∉ L from fun h => Finset.disjoint_left.mp hlc h hw]
    have hry (w) (hw : w ∈ R) : r w = y := by
      simp [r, hw, show w ∉ L from fun h => Finset.disjoint_left.mp hlr h hw,
        show w ∉ C from fun h => Finset.disjoint_left.mp hdis h hw]
    have hrx : r x = x := by simp [r, hxL, hxC, hxR]
    have hroot (i) (hi : i ∈ roots) : i = o ∨ i = p ∨ i = y ∨ i = x := by
      simpa only [roots, mem_insert, mem_singleton] using hi
    have hrootsT : roots ⊆ T := by
      intro i hi
      rcases hroot i hi with eq | eq | eq | eq <;> rw [eq]
      · exact hUT ho
      · exact hpT
      · exact hyT
      · exact hxT
    have hcover (w) (hw : w ∈ T) : w ∈ M (r w) := by
      rcases hcases w hw with hu | eq | eq | eq | eq
      · simpa only [hro w (hUL w hu), hMo] using hUL w hu
      · rwa [eq, hrp p hpC, hMp]
      · rwa [eq, hrp q hqC, hMp]
      · simp [eq, hrx, hMx]
      · rwa [eq, hry y hyR, hMy]
    have hfibre (i) (hi : i ∈ roots) (w) (hw : w ∈ T) :
        w ∈ M i ↔ r w = i := by
      refine ⟨?_, fun eq => eq ▸ hcover w hw⟩
      intro hm
      rcases hroot i hi with eq | eq | eq | eq
      · rw [eq, hMo] at hm
        exact (hro w hm).trans eq.symm
      · rw [eq, hMp] at hm
        exact (hrp w hm).trans eq.symm
      · rw [eq, hMy] at hm
        exact (hry w hm).trans eq.symm
      · rw [eq, hMx] at hm
        rw [mem_singleton.mp hm, hrx, eq]
    have hin (i : Fin G.n) (I : Finset (Fin G.n))
        (hID : I ⊆ D) (hfI : ∀ w ∈ I, f w = f i) :
        G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
      intro a ha b hb _ hab
      exact hf a (hID ha) b (hID hb) hab ((hfI a ha).trans (hfI b hb).symm)
    have hCs : C ⊆ D := fun w hw => hCR (mem_union.mpr (Or.inl hw))
    have hRs : R ⊆ D := fun w hw => hCR (mem_union.mpr (Or.inr hw))
    have hxs : ({x} : Finset (Fin G.n)) ⊆ D := by
      intro w hw
      rw [mem_singleton.mp hw]
      exact mem_union.mpr (Or.inr hxT)
    have howned (i) (hi : i ∈ roots) :
        M i ⊆ D ∧ (∀ w ∈ T, w ∈ M i ↔ r w = i) ∧
          (∀ a ∈ M i, ∀ b ∈ M i, Within G.graph (fun w => w ∈ M i) a b) ∧
          G.graph.IsIndepSet (↑(M i ∩ T) : Set (Fin G.n)) := by
      refine ⟨?_, hfibre i hi, ?_⟩
      · rcases hroot i hi with eq | eq | eq | eq <;> rw [eq]
        · rw [hMo]
          exact fun w hw => (hLH w hw).1
        · rw [hMp]
          exact hCs
        · rw [hMy]
          exact hRs
        · rw [hMx]
          exact hxs
      · rcases hroot i hi with eq | eq | eq | eq <;> rw [eq]
        · rw [hMo]
          refine ⟨fun a ha b hb =>
            (hLpath ((hL a).mp ha)).reverse.trans (hLpath ((hL b).mp hb)), ?_⟩
          apply hin o
          · exact fun w hw => (hLH w (mem_inter.mp hw).1).1
          · intro w hw
            obtain ⟨hl, ht⟩ := mem_inter.mp hw
            rw [hfU w (hLT w hl ht), hfU o ho]
        · rw [hMp]
          refine ⟨hc, ?_⟩
          apply hin p
          · exact fun w hw => hCs (mem_inter.mp hw).1
          · intro w hw
            rw [hC] at hw
            rcases (show w = p ∨ w = q by simpa only [mem_insert, mem_singleton] using hw)
              with hwp | hwq
            · rw [hwp]
            · rw [hwq, hfq, hfp]
        · rw [hMy]
          refine ⟨hr, ?_⟩
          apply hin y
          · exact fun w hw => hRs (mem_inter.mp hw).1
          · intro w hw
            rw [hR] at hw
            rw [mem_singleton.mp hw]
        · rw [hMx]
          constructor
          · intro a ha b hb
            rw [(mem_singleton.mp ha).trans (mem_singleton.mp hb).symm]
            exact .refl hb
          · apply hin x
            · exact fun w hw => hxs (mem_inter.mp hw).1
            · intro w hw
              rw [mem_singleton.mp (mem_inter.mp hw).1]
    have hpair (i) (hi : i ∈ roots) (j) (hj : j ∈ roots) (hne : i ≠ j) :
        Disjoint (M i) (M j) := by
      have hlx := hsx L hxL
      have hcx := hsx C hxC
      have hrx' := hsx R hxR
      rcases hroot i hi with ei | ei | ei | ei <;>
        rcases hroot j hj with ej | ej | ej | ej <;>
        rw [ei, ej] at hne ⊢ <;>
        simp only [hMo, hMp, hMy, hMx] <;>
        first
        | exact (hne rfl).elim
        | assumption
        | exact Disjoint.symm (by assumption)
    have hABT : Disjoint A (B ∪ T) := Finset.disjoint_left.mpr fun w ha hw =>
      (hBT w).mp hw ha
    have hBTd : Disjoint B T := Finset.disjoint_left.mpr fun w hb hw =>
      ((hT w).mp hw).2 hb
    obtain ⟨k, hk, hsame, hdiff⟩ :=
      RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
        G A B T roots r M hcrit hABT hBTd hA hrootsT
        (fun w _ => by
          by_cases hLw : w ∈ L <;> by_cases hCw : w ∈ C <;> by_cases hRw : w ∈ R <;>
            simp [r, roots, hLw, hCw, hRw])
        (fun i hi => by
          rcases hroot i hi with eq | eq | eq | eq <;> rw [eq]
          · exact hro o (hUL o ho)
          · exact hrp p hpC
          · exact hry y hyR
          · exact hrx)
        howned hpair
    have hkpq : k p = k q := hsame p hpT q hqT ((hrp p hpC).trans (hrp q hqC).symm)
    have hkyp : k y ≠ k p := by
      have hn : r p ≠ r y := by rwa [hrp p hpC, hry y hyR]
      have hl : ∃ a ∈ M (r p), ∃ b ∈ M (r y), G.graph.Adj a b := by
        simpa only [hrp p hpC, hry y hyR, hMp, hMy] using hcontact
      exact (hdiff p hpT y hyT hn hl).symm
    have hkyx : k y ≠ k x :=
      hk y (mem_union.mpr (Or.inr hyT)) x (mem_union.mpr (Or.inr hxT)) hxy.symm
    have hkcross (a) (ha : a ∈ U) (b) (hb : b ∈ T) (hbu : b ∉ U) : k a ≠ k b := by
      obtain ⟨z, hz, hbz⟩ := hdom b (mem_sdiff.mpr ⟨hb, hbu⟩)
      have hao := hro a (hUL a ha)
      apply hdiff a (hUT ha) b hb
      · intro eq
        have hbL := hcover b hb
        rw [← eq, hao, hMo] at hbL
        exact hbu (hLT b hbL hb)
      · refine ⟨z, ?_, b, hcover b hb, hbz.symm⟩
        rw [hao, hMo]
        exact hUL z hz
    let P := k p = k x
    obtain ⟨hp, hq, hy, _⟩ := hdW P
    apply hglue (d P) k (hdprop P) hk
    refine unf_match hcases (hp.trans hq.symm) hkpq
      (by rw [hy, hp]; decide) hkyp (hdyx P) hkyx (hdpx P) ?_ ?_ hkcross
    · intro a ha b hb
      have hk' := hsame a (hUT ha) b (hUT hb)
        ((hro a (hUL a ha)).trans (hro b (hUL b hb)).symm)
      simp [hdU P a ha, hdU P b hb, hk']
    · intro a ha b hb hbu eq
      obtain ⟨z, hz, hbz⟩ := hdom b (mem_sdiff.mpr ⟨hb, hbu⟩)
      exact hdprop P b (mem_union.mpr (Or.inr hb)) z (hUD hz) hbz
        (eq.symm.trans ((hdU P a ha).trans (hdU P z hz).symm))
  · have hsmall (a) (ha : a ∈ U) : ¬ ∀ b ∈ U, Within G.graph H a b :=
      fun h => hbig ⟨a, ha, h⟩
    have hKin : Set.InjOn K (↑U : Set (Fin G.n)) := by
      apply Finset.card_image_iff.mp
      exact hK.trans hcard.symm
    have hres (a) (ha : a ∈ U) (b) (hb : b ∈ U)
        (h : Within G.graph (fun w => w ∈ N) a b) : a = b := by
      apply hKin ha hb
      ext w
      simp only [K, mem_filter]
      exact ⟨fun ⟨hw, h'⟩ => ⟨hw, h.reverse.trans h'⟩,
        fun ⟨hw, h'⟩ => ⟨hw, h.trans h'⟩⟩
    let P := g p = g x
    have hQS : ∀ j : Fin 6, j ∈ ({0, 5} : Finset (Fin 6)) → j ∈ S := by
      dsimp [S]
      decide
    have hN (v) (hv : v ∈ D) (hqv : d P v ∈ ({0, 5} : Finset (Fin 6))) : v ∈ N := by
      have hfs := (hdpal P v hv).1.mp (hQS _ hqv)
      refine mem_sdiff.mpr ⟨hv, ?_⟩
      simp only [mem_union, mem_singleton]
      rintro ((hc' | hr') | eq)
      · rcases hfC v hc' with eq | eq
        · exact h1 (eq ▸ hfs)
        · exact h3 (eq ▸ hfs)
      · rcases hfR v hr' with eq | eq
        · exact h2 (eq ▸ hfs)
        · exact h3 (eq ▸ hfs)
      · exact hfout x (by simp [W]) (eq ▸ hfs)
    obtain ⟨k, hk, hkfix, hkU, hkinj⟩ :=
      unf_flexible G D N U f (d P) hUD hcard hfU (hdpal P) hN hres hsmall (hdprop P)
    have hkW (w) (hw : w ∈ W) : k w = d P w :=
      hkfix w (mem_union.mpr (Or.inr (hWT hw))) (hdout P w hw)
    have hkp := hkW p (by simp [W])
    have hkq := hkW q (by simp [W])
    have hkx := hkW x (by simp [W])
    have hky := hkW y (by simp [W])
    obtain ⟨hp, hq, hy, _⟩ := hdW P
    apply hglue k g hk hg
    refine unf_match hcases (by rw [hkp, hkq, hp, hq]) hgpq
      (by rw [hky, hkp, hy, hp]; decide) hgyp
      (by simpa only [hky, hkx] using hdyx P) hgyx
      (by simpa only [hkp, hkx] using hdpx P) ?_ ?_ ?_
    · intro a ha b hb
      exact ⟨fun h => congrArg g (hkinj ha hb h), fun h => congrArg k (hginj ha hb h)⟩
    · intro a ha b hb hbu eq
      have hm : b ∈ U ∪ W := hpart ▸ hb
      have hw := (mem_union.mp hm).resolve_left hbu
      have hs : k b ∈ S := eq ▸ hkU a ha
      exact hdout P b hw (hkW b hw ▸ hs)
    · intro a ha b hb hbu eq
      have hm : b ∈ U ∪ W := hpart ▸ hb
      have hw := (mem_union.mp hm).resolve_left hbu
      exact Finset.disjoint_left.mp hgdis (mem_image.mpr ⟨a, ha, rfl⟩)
        (mem_image.mpr ⟨b, hw, eq.symm⟩)

end PaperFour.UniqueNeighbourFinishFromPrescriptions

#print axioms PaperFour.UniqueNeighbourFinishFromPrescriptions.unique_neighbour_finish_from_prescriptions
