import PaperFour.FourPinCyclicColourBlocks
import PaperFour.RootSupport

namespace PaperFour.FourPinRimQuotientCertificate
open C21 C21.Graph Finset
open scoped Classical
private theorem rim_extend_renaming (D : Finset (Fin 4)) (f : Fin 4 → Fin 4) :
    (∀ a ∈ D, ∀ b ∈ D, f a = f b → a = b) →
      ∃ e : Equiv.Perm (Fin 4), ∀ a ∈ D, e (f a) = a := by
  induction D using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨Equiv.refl _, by simp⟩
  | @insert a D ha ih =>
      intro hf
      obtain ⟨e, he⟩ := ih (by
        intro x hx y hy hxy
        exact hf x (Finset.mem_insert.mpr (Or.inr hx))
          y (Finset.mem_insert.mpr (Or.inr hy)) hxy)
      refine ⟨e.trans (Equiv.swap (e (f a)) a), ?_⟩
      intro x hx
      change Equiv.swap (e (f a)) a (e (f x)) = x
      rcases Finset.mem_insert.mp hx with hx | hx
      · rw [hx, Equiv.swap_apply_left]
      · have hxa : x ≠ a := by
          intro h
          exact ha (by simpa only [h] using hx)
        have hxf : e (f x) ≠ e (f a) := by
          intro h
          exact hxa (hf x (Finset.mem_insert.mpr (Or.inr hx))
            a (Finset.mem_insert.mpr (Or.inl rfl)) (e.injective h))
        have hxe : e (f x) ≠ a := (he x hx).trans_ne hxa
        rw [Equiv.swap_apply_of_ne_of_ne hxf hxe, he x hx]

private theorem rim_reachable_of_within {V : Type} {H : SimpleGraph V}
    {P : V → Prop} {u v : V} (h : Within H P u v) :
    (H.induce {w | P w}).Reachable ⟨u, h.start⟩ ⟨v, h.finish⟩ := by
  induction h with
  | refl =>
      exact ⟨SimpleGraph.Walk.nil⟩
  | step q adj hz ih =>
      exact ih.trans (SimpleGraph.Adj.reachable
        (show (H.induce {w | P w}).Adj ⟨_, q.finish⟩ ⟨_, hz⟩ from adj))

private theorem rim_supported_walk_of_within {V : Type} {H : SimpleGraph V}
    {P : V → Prop} {u v : V} (h : Within H P u v) :
    ∃ w : H.Walk u v, ∀ z ∈ w.support, P z := by
  have hr := h.reverse
  clear h
  induction hr with
  | refl hu =>
      refine ⟨.nil, ?_⟩
      intro z hz
      have he := List.mem_singleton.mp hz
      rw [he]
      exact hu
  | step q adj hz ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨.cons adj.symm w, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with he | hm
      · rw [he]
        exact hz
      · exact hw x hm

theorem four_pin_rim_quotient_certificate : ∀ (G : Graph) (C : Finset (Fin G.n)) (r : Fin 4 → Fin G.n) (H : SimpleGraph (Fin G.n)) (S : Finset (Fin 4)) (g : Fin 4 → Fin 4), Function.Injective r → (∀ i, r i ∉ C) → (∀ i, H.Adj (r i) (r (i + 1))) → (∀ x ∈ C, ∀ y ∈ C, G.graph.Adj x y → H.Adj x y) → (∀ x ∈ C, ∀ i : Fin 4, G.graph.Adj x (r i) → H.Adj x (r i)) → (S.card ≤ 3 ∨ (∃ i : Fin 4, i ∈ S ∧ i + 1 ∈ S ∧ g i = g (i + 1))) → ∃ p : Fin 4 → Fin 4, let B := (univ : Finset (Fin 4)).image p; ∃ J : SimpleGraph (Sum (↥C) (↥B)), (∃ M : C21.Model J H, (∀ x : ↥C, ∀ v, M.bag (Sum.inl x) v ↔ v = x.val) ∧ (∀ b : ↥B, ∀ v, M.bag (Sum.inr b) v ↔ ∃ i, p i = b.val ∧ v = r i)) ∧ (∀ k : Sum (↥C) (↥B) → Fin 4, (∀ x y, J.Adj x y → k x ≠ k y) → ∃ h : Fin G.n → Fin 4, (∀ i ∈ S, h (r i) = g i) ∧ (∀ x ∈ C, ∀ y ∈ C, G.graph.Adj x y → h x ≠ h y) ∧ (∀ x ∈ C, ∀ i ∈ S, G.graph.Adj x (r i) → h x ≠ g i)) := by
  intro G C r H S g hr hout hcycle hCC hCr hS
  obtain ⟨p, hpin, _, hfibre, hcontact⟩ :=
    FourPinCyclicColourBlocks.four_pin_cyclic_colour_blocks S g hS
  let B := (univ : Finset (Fin 4)).image p
  let W := Sum (↥C) (↥B)
  have hmem (i : Fin 4) : p i ∈ B :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let lab (i : Fin 4) : W := Sum.inr ⟨p i, hmem i⟩
  let bag : W → Fin G.n → Prop := fun a v =>
    match a with
    | Sum.inl x => v = x.val
    | Sum.inr b => ∃ i, p i = b.val ∧ v = r i
  have hnon (a : W) : ∃ v, bag a v := by
    cases a with
    | inl x => exact ⟨x.val, rfl⟩
    | inr b =>
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp b.property
        exact ⟨r i, i, hi, rfl⟩
  have huniq (a b : W) (v : Fin G.n) (ha : bag a v) (hb : bag b v) : a = b := by
    cases a with
    | inl x =>
        change v = x.val at ha
        cases b with
        | inl y =>
            change v = y.val at hb
            exact congrArg Sum.inl (Subtype.ext (ha.symm.trans hb))
        | inr b =>
            change (∃ i, p i = b.val ∧ v = r i) at hb
            obtain ⟨i, _, hi⟩ := hb
            exact (hout i (by rw [← hi, ha]; exact x.property)).elim
    | inr a =>
        change (∃ i, p i = a.val ∧ v = r i) at ha
        obtain ⟨i, hai, hi⟩ := ha
        cases b with
        | inl x =>
            change v = x.val at hb
            exact (hout i (by rw [← hi, hb]; exact x.property)).elim
        | inr b =>
            change (∃ j, p j = b.val ∧ v = r j) at hb
            obtain ⟨j, hbj, hj⟩ := hb
            have hij : i = j := hr (hi.symm.trans hj)
            exact congrArg Sum.inr
              (Subtype.ext (hai.symm.trans ((congrArg p hij).trans hbj)))
  have hnear (i j : Fin 4) (hij : i + 1 = j ∨ j + 1 = i) :
      H.Adj (r i) (r j) := by
    rcases hij with h | h
    · rw [← h]
      exact hcycle i
    · rw [← h]
      exact (hcycle j).symm
  have hwithin (a : W) (u v : Fin G.n) (hu : bag a u) (hv : bag a v) :
      Within H (bag a) u v := by
    cases a with
    | inl x =>
        change u = x.val at hu
        change v = x.val at hv
        rw [hu, hv]
        exact .refl rfl
    | inr b =>
        change (∃ i, p i = b.val ∧ u = r i) at hu
        change (∃ j, p j = b.val ∧ v = r j) at hv
        obtain ⟨i, hi, hui⟩ := hu
        obtain ⟨j, hj, hvj⟩ := hv
        rw [hui, hvj]
        have bi : bag (Sum.inr b) (r i) := ⟨i, hi, rfl⟩
        have bj : bag (Sum.inr b) (r j) := ⟨j, hj, rfl⟩
        rcases hfibre i j (hi.trans hj.symm) with he | hn | ⟨l, hl, hil, hlj⟩
        · rw [he]
          exact .refl bj
        · exact .step (.refl bi) (hnear i j hn) bj
        · have bl : bag (Sum.inr b) (r l) := ⟨l, hl.trans hi, rfl⟩
          exact .step (.step (.refl bi) (hnear i l hil) bl) (hnear l j hlj) bj
  have hpre (a : W) (u v : {w // bag a w}) :
      (H.induce {w | bag a w}).Reachable u v :=
    rim_reachable_of_within (hwithin a u.val v.val u.property v.property)
  let J : SimpleGraph W :=
    { Adj := fun a b => a ≠ b ∧ ∃ u v, bag a u ∧ bag b v ∧ H.Adj u v
      symm := by
        first
        | intro a b hab
        | constructor
          intro a b hab
        obtain ⟨hne, u, v, hu, hv, he⟩ := hab
        exact ⟨hne.symm, v, u, hv, hu, he.symm⟩
      loopless := by
        first
        | intro a ha
        | constructor
          intro a ha
        exact ha.1 rfl }
  have hlink {a b : W} (hab : J.Adj a b) :
      ∃ u v, bag a u ∧ bag b v ∧ H.Adj u v := hab.2
  let M : C21.Model J H := by
    constructor
    all_goals
      first
      | exact bag
      | exact hnon
      | exact huniq
      | exact hpre
      | exact hwithin
      | exact hlink
      | intro a
        change (H.induce {w | bag a w}).Connected
        obtain ⟨v, hv⟩ := hnon a
        have hn : Nonempty {w // bag a w} := ⟨⟨v, hv⟩⟩
        letI : Nonempty {w // bag a w} := hn
        constructor
        all_goals first | exact hpre a | exact hn
      | intro a b hab
        apply Set.disjoint_left.mpr
        intro v ha hb
        exact hab (huniq a b v ha hb)
      | intro a u v hu hv
        exact hpre a ⟨u, hu⟩ ⟨v, hv⟩
      | intro a u v hu hv
        exact rim_supported_walk_of_within (hwithin a u v hu hv)
      | intro a b hab
        obtain ⟨u, v, hu, hv, he⟩ := hlink hab
        first
        | exact ⟨u, hu, v, hv, he⟩
        | exact ⟨u, v, he, hu, hv⟩
      | intros
        solve_by_elim [hnon, huniq, hpre, hwithin, hlink, rim_supported_walk_of_within]
  refine ⟨p, J, ⟨M, ?_, ?_⟩, ?_⟩
  · intro x v
    change bag (Sum.inl x) v ↔ v = x.val
    rfl
  · intro b v
    change bag (Sum.inr b) v ↔ ∃ i, p i = b.val ∧ v = r i
    rfl
  · intro k hk
    have hclique (a b : ↥B) (hab : a.val ≠ b.val) :
        J.Adj (Sum.inr a) (Sum.inr b) := by
      obtain ⟨i, j, hi, hj, hij⟩ :=
        hcontact a.val a.property b.val b.property hab
      refine ⟨?_, r i, r j, ⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, hnear i j hij⟩
      intro he
      exact hab (congrArg Subtype.val (Sum.inr.inj he))
    let f (a : Fin 4) : Fin 4 :=
      if ha : a ∈ B then k (Sum.inr ⟨a, ha⟩) else 0
    obtain ⟨e, he⟩ := rim_extend_renaming B f (by
      intro a ha b hb hf
      by_contra hab
      exact hk _ _ (hclique ⟨a, ha⟩ ⟨b, hb⟩ hab)
        (by simpa only [f, dif_pos ha, dif_pos hb] using hf))
    let h (v : Fin G.n) : Fin 4 :=
      if hv : v ∈ C then e (k (Sum.inl ⟨v, hv⟩))
      else if hv : ∃ i, v = r i then e (k (lab (Classical.choose hv))) else 0
    have hlC (x : Fin G.n) (hx : x ∈ C) :
        h x = e (k (Sum.inl ⟨x, hx⟩)) := by
      simp only [h, dif_pos hx]
    have hlr (i : Fin 4) : h (r i) = e (k (lab i)) := by
      have hex : ∃ j, r i = r j := ⟨i, rfl⟩
      have hi : Classical.choose hex = i := hr (Classical.choose_spec hex).symm
      simp only [h, dif_neg (hout i), dif_pos hex, hi]
    have hlp (i : Fin 4) : h (r i) = p i := by
      rw [hlr]
      simpa only [f, dif_pos (hmem i), lab] using he (p i) (hmem i)
    refine ⟨h, ?_, ?_, ?_⟩
    · intro i hi
      exact (hlp i).trans (hpin i hi)
    · intro x hx y hy hxy
      have hj : J.Adj (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩) := by
        refine ⟨?_, x, y, rfl, rfl, hCC x hx y hy hxy⟩
        intro heq
        exact hxy.ne (congrArg Subtype.val (Sum.inl.inj heq))
      rw [hlC x hx, hlC y hy]
      exact fun heq => hk _ _ hj (e.injective heq)
    · intro x hx i hi hxi
      have hj : J.Adj (Sum.inl ⟨x, hx⟩) (lab i) := by
        refine ⟨?_, x, r i, rfl, ⟨i, rfl, rfl⟩, hCr x hx i hxi⟩
        intro heq
        cases heq
      rw [← hpin i hi, ← hlp i, hlC x hx, hlr i]
      exact fun heq => hk _ _ hj (e.injective heq)

end PaperFour.FourPinRimQuotientCertificate

#print axioms PaperFour.FourPinRimQuotientCertificate.four_pin_rim_quotient_certificate
