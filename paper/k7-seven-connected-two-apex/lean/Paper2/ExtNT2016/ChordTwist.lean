module

public import Paper2.ExtNT2016.UnitedChord
public import Paper2.MobiusPinwheel
import Paper2.Elementary

/-! The two complementary intervals at a vane chord give the swapped
return of a Möbius ladder, retaining six complete vanes. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

abbrev AllVanes := (univ : Set (Fin 52))
abbrev AllPinwheelVertex := PinwheelVertex AllVanes

private abbrev rim (s : Fin 2) (i : Fin 104) : AllPinwheelVertex := .inl (s, i)
private abbrev vane (i : Fin 52) : AllPinwheelVertex := .inr (.inl ⟨i, trivial⟩)
private abbrev hub (a : Fin 2) : AllPinwheelVertex := .inr (.inr a)

private abbrev chordGraph (a b : Fin 52) :=
  pinwheelWithVaneChord AllVanes ⟨a, trivial⟩ ⟨b, trivial⟩

private def rungIndex (i : Fin 52) : Fin 104 := ⟨2 * i.val + 1, by omega⟩

private theorem pinwheel_rim (s : Fin 2) (i : Fin 104) :
    (pinwheel AllVanes).Adj (rim s i) (rim s (i + 1)) :=
  ⟨fun h => LadderEdge.ends_ne (.rim s i) (Sum.inl.inj h),
    Or.inl ⟨.rim s i, fun _ he => LadderEdge.noConfusion he, rfl, rfl⟩⟩

private theorem pinwheel_rung (i : Fin 104) (he : i.val % 2 = 0) :
    (pinwheel AllVanes).Adj (rim 0 i) (rim 1 i) := by
  refine ⟨by simp, Or.inl ⟨.rung i, ?_, rfl, rfl⟩⟩
  intro j h
  have hv := congrArg Fin.val (OrdinaryPinwheel.LadderEdge.rung.inj h)
  change i.val = 2 * j.val.val + 1 at hv
  omega

private theorem pinwheel_vane (s : Fin 2) (i : Fin 52) :
    (pinwheel AllVanes).Adj (rim s (rungIndex i)) (vane i) := by
  refine ⟨by simp, Or.inl ?_⟩
  fin_cases s
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem pinwheel_hub (i : Fin 52) (a : Fin 2) :
    (pinwheel AllVanes).Adj (vane i) (hub a) :=
  ⟨by simp, Or.inl trivial⟩

private theorem added_chord {a b : Fin 52} (h : a ≠ b) :
    (chordGraph a b).Adj (vane a) (vane b) :=
  Or.inr ⟨rfl, fun he => h (congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj he)))⟩

private def afterRung (b : Fin 52) (hb : b.val < 51) : Fin 104 :=
  ⟨2 * b.val + 2, by omega⟩

private abbrev output := MobiusPinwheel.Vertex 12

/-- The two tails beyond rung 11 belong to the last rail bags. The chord
is used by the rim-zero tail. The other tail changes rims on the next rung. -/
private def owner (b : Fin 52) (hb : b.val < 51) : AllPinwheelVertex → Option output
  | .inl (s, k) =>
    if hk : k.val < 11 then some (MobiusPinwheel.rail s ⟨k.val, by omega⟩)
    else if s = 0 then
      if k.val < (afterRung b hb).val then some (MobiusPinwheel.rail 0 11)
      else some (MobiusPinwheel.rail 1 11)
    else if k.val ≤ (afterRung b hb).val then some (MobiusPinwheel.rail 1 11)
    else if k.val = 103 then some (MobiusPinwheel.rail 0 11) else none
  | .inr (.inl i) =>
    if hi : i.val.val < 6 then some (MobiusPinwheel.vane ⟨i.val.val, hi⟩)
    else if i.val = b ∨ i.val = 51 then some (MobiusPinwheel.rail 0 11) else none
  | .inr (.inr a) => some (MobiusPinwheel.hub a)

private def owned (b : Fin 52) (hb : b.val < 51) (x : output) : Set AllPinwheelVertex :=
  {v | owner b hb v = some x}

private def stretch (s : Fin 2) (a b : Fin 104) : Set AllPinwheelVertex :=
  {x | ∃ i : Fin 104, a.val ≤ i.val ∧ i.val ≤ b.val ∧ x = rim s i}

private theorem stretch_mem (s : Fin 2) {a b i : Fin 104} (ha : a.val ≤ i.val)
    (hb : i.val ≤ b.val) : rim s i ∈ stretch s a b :=
  ⟨i, ha, hb, rfl⟩

private theorem stretch_connected {J : SimpleGraph AllPinwheelVertex} (hJ : pinwheel AllVanes ≤ J)
    (s : Fin 2) (a b : Fin 104) (hab : a.val ≤ b.val) : (J.induce (stretch s a b)).Connected := by
  let lift (i : Fin 104) (hi : a.val ≤ i.val) (hi' : i.val ≤ b.val) : stretch s a b :=
    ⟨rim s i, stretch_mem s hi hi'⟩
  let root := lift a le_rfl hab
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨root, ?_⟩
  have reach (n : ℕ) : ∀ (i : Fin 104) (hi : a.val ≤ i.val) (hi' : i.val ≤ b.val),
      i.val = n → (J.induce (stretch s a b)).Reachable root (lift i hi hi') := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi hi' he
      by_cases h : i = a
      · subst i
        exact Reachable.rfl
      · have hne : i.val ≠ a.val := fun e => h (Fin.ext e)
        let j : Fin 104 := ⟨i.val - 1, by omega⟩
        have hj : j.val + 1 = i.val := by
          dsimp [j]
          omega
        have heq : j + 1 = i := by
          apply Fin.ext
          rw [Fin.val_add, Fin.val_one, hj, Nat.mod_eq_of_lt i.isLt]
        have hd := pinwheel_rim s j
        rw [heq] at hd
        have step : (J.induce (stretch s a b)).Adj (lift j (by omega) (by omega)) (lift i hi hi') :=
          hJ hd
        exact (ih j.val (by omega) j (by omega) (by omega) rfl).trans step.reachable
  intro x
  obtain ⟨i, hi, hi', he⟩ := x.property
  have hx : x = lift i hi hi' := Subtype.ext he
  rw [hx]
  exact reach i.val i hi hi' rfl

private theorem singleton_connected {X : Type} (J : SimpleGraph X) (x : X) :
    (J.induce ({x} : Set X)).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  let root : ↥({x} : Set X) := ⟨x, rfl⟩
  refine ⟨root, fun y => ?_⟩
  rw [show y = root from Subtype.ext y.property]

private theorem insert_connected {J : SimpleGraph AllPinwheelVertex} {D : Set AllPinwheelVertex}
    (hD : (J.induce D).Connected) {x y : AllPinwheelVertex} (hy : y ∈ D) (h : J.Adj x y) :
    (J.induce (insert x D)).Connected := by
  rw [← singleton_union]
  exact connected_induce_union (singleton_connected J x).preconnected hD.preconnected rfl hy h

private def topTail (b : Fin 52) : Set AllPinwheelVertex :=
  insert (rim 1 103) (insert (vane 51) (insert (vane b) (stretch 0 11 (rungIndex b))))

private def bottomTail (b : Fin 52) (hb : b.val < 51) : Set AllPinwheelVertex :=
  stretch 1 11 (afterRung b hb) ∪ stretch 0 (afterRung b hb) 103

private theorem topTail_connected (b : Fin 52) (hl : 6 ≤ b.val) (hb : b.val < 51) :
    ((chordGraph 51 b).induce (topTail b)).Connected := by
  apply insert_connected
  · apply insert_connected
    · apply insert_connected
      · exact stretch_connected le_sup_left 0 11 (rungIndex b) (by dsimp [rungIndex]; omega)
      · exact stretch_mem 0 (by dsimp [rungIndex]; omega) le_rfl
      · exact Or.inl (pinwheel_vane 0 b).symm
    · exact Or.inl rfl
    · exact added_chord (by intro h; have := congrArg Fin.val h; omega)
  · exact Or.inl rfl
  · exact Or.inl (pinwheel_vane 1 51)

private theorem bottomTail_connected (b : Fin 52) (hl : 6 ≤ b.val) (hb : b.val < 51) :
    ((chordGraph 51 b).induce (bottomTail b hb)).Connected := by
  have hl' : 11 ≤ (afterRung b hb).val := by dsimp [afterRung]; omega
  have hb' : (afterRung b hb).val ≤ 103 := by dsimp [afterRung]; omega
  exact connected_induce_union
    (stretch_connected le_sup_left 1 11 (afterRung b hb) hl').preconnected
    (stretch_connected le_sup_left 0 (afterRung b hb) 103 hb').preconnected
    (stretch_mem 1 hl' le_rfl) (stretch_mem 0 le_rfl hb')
    (Or.inl (pinwheel_rung _ (by dsimp [afterRung]; omega)).symm)

private theorem rim_mem_stretch {s t : Fin 2} {a b i : Fin 104} :
    rim t i ∈ stretch s a b ↔ t = s ∧ a.val ≤ i.val ∧ i.val ≤ b.val := by
  change (∃ j : Fin 104, a.val ≤ j.val ∧ j.val ≤ b.val ∧
    rim t i = rim s j) ↔ _
  simp only [Sum.inl.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨j, ha, hb, ht, hj⟩ => hj ▸ ⟨ht, ha, hb⟩,
    fun ⟨ht, ha, hb⟩ => ⟨i, ha, hb, ht, rfl⟩⟩

private theorem side_cases (s : Fin 2) : s = 0 ∨ s = 1 := by
  fin_cases s <;> decide

private theorem owned_top (b : Fin 52) (hl : 6 ≤ b.val) (hb : b.val < 51) :
    owned b hb (MobiusPinwheel.rail 0 11) = topTail b := by
  ext v
  rcases v with ⟨s, k⟩ | (i | a)
  · rcases side_cases s with rfl | rfl
    · by_cases h : k.val < 11
      · simp [owned, owner, h, topTail, rim_mem_stretch, rungIndex]
        simp only [Fin.ext_iff]
        omega
      · by_cases h' : k.val < 2 * b.val + 2
        · simp [owned, owner, h, h', topTail, rim_mem_stretch, rungIndex, afterRung]
          omega
        · simp [owned, owner, h, h', topTail, rim_mem_stretch, rungIndex, afterRung]
          omega
    · by_cases h : k.val < 11
      · simp [owned, owner, h, topTail, rim_mem_stretch]
        simp only [Fin.ext_iff]
        omega
      · by_cases h' : k.val ≤ 2 * b.val + 2
        · simp [owned, owner, h, h', topTail, rim_mem_stretch, afterRung]
          simp only [Fin.ext_iff]
          omega
        · simp [owned, owner, h, h', topTail, rim_mem_stretch, afterRung]
          simp only [Fin.ext_iff]
          omega
  · by_cases h : i.val.val < 6
    · simp [owned, owner, h, topTail, stretch, Subtype.ext_iff]
      simp only [Fin.ext_iff]
      omega
    · by_cases h' : i.val = b ∨ i.val = 51
      · simp [owned, owner, h, h', topTail, stretch, Subtype.ext_iff]
        exact h'.symm
      · simp [owned, owner, h, h', topTail, stretch, Subtype.ext_iff]
        exact ⟨fun he => h' (Or.inr he), fun he => h' (Or.inl he)⟩
  · simp [owned, owner, topTail, stretch]

private theorem owned_bottom (b : Fin 52) (hl : 6 ≤ b.val) (hb : b.val < 51) :
    owned b hb (MobiusPinwheel.rail 1 11) = bottomTail b hb := by
  ext v
  rcases v with ⟨s, k⟩ | (i | a)
  · rcases side_cases s with rfl | rfl
    · by_cases h : k.val < 11
      · simp [owned, owner, h, bottomTail, rim_mem_stretch, afterRung]
        omega
      · by_cases h' : k.val < 2 * b.val + 2
        · simp [owned, owner, h, h', bottomTail, rim_mem_stretch, afterRung]
        · simp [owned, owner, h, h', bottomTail, rim_mem_stretch, afterRung]
          omega
    · by_cases h : k.val < 11
      · simp [owned, owner, h, bottomTail, rim_mem_stretch, afterRung]
        simp only [Fin.ext_iff]
        omega
      · by_cases h' : k.val ≤ 2 * b.val + 2
        · simp [owned, owner, h, h', bottomTail, rim_mem_stretch, afterRung]
          omega
        · by_cases h'' : k.val = 103 <;>
            simp [owned, owner, h, h', h'', bottomTail, rim_mem_stretch, afterRung]
  · by_cases h : i.val.val < 6
    · simp [owned, owner, h, bottomTail, stretch]
    · by_cases h' : i.val = b ∨ i.val = 51 <;>
        simp [owned, owner, h, h', bottomTail, stretch]
  · simp [owned, owner, bottomTail, stretch]

private theorem owned_early_rim (b : Fin 52) (hb : b.val < 51) (s : Fin 2) (i : Fin 12)
    (hi : i.val < 11) :
    owned b hb (MobiusPinwheel.rail s i) = {rim s (i.castLE (by decide))} := by
  ext v
  rcases v with ⟨t, k⟩ | (j | a)
  · by_cases hk : k.val < 11
    · simp [owned, owner, hk]
      simp only [Fin.ext_iff, Fin.val_castLE]
      exact fun _ => trivial
    · have he : k ≠ i.castLE (by decide) := fun h => hk (h ▸ hi)
      simp only [owned, mem_ofPred_eq, owner, dite_eq_right hk, mem_singleton_iff, Sum.inl.injEq,
        Prod.mk.injEq, he, and_false, iff_false]
      split <;> split
      all_goals (simp; simp only [Fin.ext_iff]; omega)
  · by_cases hj : j.val.val < 6
    · simp [owned, owner, hj]
    · by_cases h : j.val = b ∨ j.val = 51
      · simp [owned, owner, hj, h]
        simp only [Fin.ext_iff]
        omega
      · simp [owned, owner, hj, h]
  · simp [owned, owner]

private theorem owned_vane (b : Fin 52) (hb : b.val < 51) (i : Fin 6) :
    owned b hb (MobiusPinwheel.vane i) = {vane (i.castLE (by decide))} := by
  ext v
  rcases v with ⟨t, k⟩ | (j | a)
  · simp only [owned, mem_ofPred_eq, owner, mem_singleton_iff, reduceCtorEq, iff_false]
    split
    · simp
    · split <;> split <;> simp
  · by_cases hj : j.val.val < 6
    · simp [owned, owner, hj, Subtype.ext_iff]
      simp only [Fin.ext_iff, Fin.val_castLE]
    · have hne : j.val ≠ i.castLE (by decide) := fun h => hj (h ▸ i.isLt)
      by_cases h : j.val = b ∨ j.val = 51 <;> simp [owned, owner, hj, h, Subtype.ext_iff, hne]
  · simp [owned, owner]

private theorem owned_hub (b : Fin 52) (hb : b.val < 51) (a : Fin 2) :
    owned b hb (MobiusPinwheel.hub a) = {hub a} := by
  ext v
  rcases v with ⟨t, k⟩ | (j | c)
  · simp only [owned, mem_ofPred_eq, owner, mem_singleton_iff, reduceCtorEq, iff_false]
    split
    · simp
    · split <;> split <;> simp
  · by_cases hj : j.val.val < 6
    · simp [owned, owner, hj]
    · by_cases h : j.val = b ∨ j.val = 51 <;> simp [owned, owner, hj, h]
  · simp [owned, owner]

private theorem in_owned_rim (b : Fin 52) (hl : 6 ≤ b.val) (hb : b.val < 51)
    (s : Fin 2) (i : Fin 12) :
    rim s (i.castLE (by decide)) ∈ owned b hb (MobiusPinwheel.rail s i) := by
  by_cases hi : i.val < 11
  · rw [owned_early_rim b hb s i hi]
    exact rfl
  · have he : i = 11 := Fin.ext (by have := i.isLt; omega)
    subst i
    rcases side_cases s with rfl | rfl
    · rw [owned_top b hl hb]
      exact Or.inr (Or.inr (Or.inr (stretch_mem 0 le_rfl (by dsimp [rungIndex]; omega))))
    · rw [owned_bottom b hl hb]
      exact Or.inl (stretch_mem 1 le_rfl (by dsimp [afterRung]; omega))

private theorem normalized_contact (b : Fin 52) (hl : 6 ≤ b.val) (hb : b.val < 51)
    {u v : output} (h : MobiusPinwheel.relation u v) :
    ∃ x ∈ owned b hb u, ∃ y ∈ owned b hb v, (chordGraph 51 b).Adj x y := by
  rcases u with ⟨s, i⟩ | (i | a) <;> rcases v with ⟨t, j⟩ | (j | c) <;>
    try exact False.elim h
  · rcases h with ⟨rfl, hstep⟩ | ⟨hst, hi, hj⟩ | ⟨rfl, rfl, rfl, he⟩
    · refine ⟨_, in_owned_rim b hl hb s i, _, in_owned_rim b hl hb s j, Or.inl ?_⟩
      have heq : i.castLE (by decide : 12 ≤ 104) + 1 = j.castLE (by decide) := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one, Fin.val_castLE, Fin.val_castLE, hstep,
          Nat.mod_eq_of_lt (by have := j.isLt; omega)]
      exact heq ▸ pinwheel_rim s (i.castLE (by decide))
    · have hi' : i = 11 := Fin.ext (by omega)
      have hj' : j = 0 := Fin.ext hj
      subst i j
      refine ⟨rim t 103, ?_, _, in_owned_rim b hl hb t 0, Or.inl (pinwheel_rim t 103)⟩
      rcases side_cases s with rfl | rfl <;> rcases side_cases t with rfl | rfl
      · exact (hst rfl).elim
      · rw [owned_top b hl hb]
        exact Or.inl rfl
      · rw [owned_bottom b hl hb]
        exact Or.inr (stretch_mem 0 (by dsimp [afterRung]; omega) le_rfl)
      · exact (hst rfl).elim
    · exact ⟨_, in_owned_rim b hl hb 0 i, _, in_owned_rim b hl hb 1 i,
        Or.inl (pinwheel_rung _ he)⟩
  · refine ⟨_, in_owned_rim b hl hb s i, vane (j.castLE (by decide)), ?_, Or.inl ?_⟩
    · rw [owned_vane b hb j]
      exact rfl
    · have heq : i.castLE (by decide : 12 ≤ 104) = rungIndex (j.castLE (by decide)) :=
        Fin.ext h
      exact heq.symm ▸ pinwheel_vane s (j.castLE (by decide))
  · refine ⟨vane (i.castLE (by decide)), ?_, hub c, ?_, Or.inl (pinwheel_hub _ _)⟩
    · rw [owned_vane b hb i]
      exact rfl
    · rw [owned_hub b hb c]
      exact rfl

private theorem normalized_mobius (b : Fin 52) (hl : 6 ≤ b.val) (hb : b.val < 51) :
    IsMinor (MobiusPinwheel.graph 12) (chordGraph 51 b) := by
  refine ⟨⟨owned b hb, ?_, ?_, ?_⟩⟩
  · rintro (⟨s, i⟩ | (i | a))
    · by_cases hi : i.val < 11
      · rw [owned_early_rim b hb s i hi]
        exact singleton_connected _ _
      · have he : i = 11 := Fin.ext (by have := i.isLt; omega)
        subst i
        rcases side_cases s with rfl | rfl
        · rw [owned_top b hl hb]
          exact topTail_connected b hl hb
        · rw [owned_bottom b hl hb]
          exact bottomTail_connected b hl hb
    · rw [owned_vane b hb i]
      exact singleton_connected _ _
    · rw [owned_hub b hb a]
      exact singleton_connected _ _
  · intro i j hij
    exact Set.disjoint_left.2 (fun _ hi hj => hij (Option.some.inj (hi.symm.trans hj)))
  · intro u v huv
    rcases huv.2 with h | h
    · exact normalized_contact b hl hb h
    · obtain ⟨y, hy, x, hx, hxy⟩ := normalized_contact b hl hb h
      exact ⟨x, hx, y, hy, hxy.symm⟩

private def double (t : Fin 52) : Fin 104 := ⟨2 * t.val, by omega⟩

private def rotate (t : Fin 52) : AllPinwheelVertex → AllPinwheelVertex
  | .inl (s, i) => rim s (i + double t)
  | .inr (.inl i) => vane (i.val + t)
  | .inr (.inr a) => hub a

private theorem rotate_injective (t : Fin 52) : Function.Injective (rotate t) := by
  rintro (⟨s, i⟩ | (i | a)) (⟨r, j⟩ | (j | b)) h
  all_goals simp [rotate, Subtype.ext_iff] at h ⊢
  all_goals exact h

private theorem rotate_rungIndex (i t : Fin 52) :
    rungIndex (i + t) = rungIndex i + double t := by
  apply Fin.ext
  simp only [rungIndex, double, Fin.val_add]
  omega

private theorem unmarked_iff_even (i : Fin 104) :
    unmarked AllVanes (.rung i) ↔ i.val % 2 = 0 := by
  constructor
  · intro h
    by_contra! hi
    let j : Fin 52 := ⟨i.val / 2, by omega⟩
    have he : i = rungIndex j := Fin.ext (by dsimp [rungIndex, j]; omega)
    exact h ⟨j, trivial⟩ (congrArg OrdinaryPinwheel.LadderEdge.rung he)
  · intro he j h
    have hv := congrArg Fin.val (OrdinaryPinwheel.LadderEdge.rung.inj h)
    change i.val = 2 * j.val.val + 1 at hv
    omega

private theorem rotate_relation (t : Fin 52) {u v : AllPinwheelVertex}
    (h : pinwheelRelation AllVanes u v) : pinwheelRelation AllVanes (rotate t u) (rotate t v) := by
  rcases u with u | (i | a) <;> rcases v with v | (j | b) <;> try exact False.elim h
  · obtain ⟨e, he, rfl, rfl⟩ := h
    cases e with
    | rim s k =>
      exact ⟨.rim s (k + double t), fun _ hh => OrdinaryPinwheel.LadderEdge.noConfusion hh,
        rfl, congrArg (fun l => (s, l)) (add_right_comm k (double t) 1)⟩
    | rung k =>
      refine ⟨.rung (k + double t), (unmarked_iff_even _).mpr ?_, rfl, rfl⟩
      have hp := (unmarked_iff_even k).mp he
      simp only [Fin.val_add, double]
      omega
  · rcases h with rfl | rfl
    · exact Or.inl (congrArg (fun k => ((0 : Fin 2), k)) (rotate_rungIndex j.val t).symm)
    · exact Or.inr (congrArg (fun k => ((1 : Fin 2), k)) (rotate_rungIndex j.val t).symm)
  · exact trivial

private def rotate_chord_hom (t a b : Fin 52) :
    chordGraph a b →g chordGraph (a + t) (b + t) where
  toFun := rotate t
  map_rel' := by
    intro u v h
    rcases h with h | h
    · exact Or.inl ⟨(rotate_injective t).ne h.1, h.2.imp (rotate_relation t) (rotate_relation t)⟩
    · exact Or.inr ⟨congrArg (Sym2.map (rotate t)) (show s(u, v) = s(vane a, vane b) from h.1),
        (rotate_injective t).ne h.2⟩

private theorem shifted_mobius (a b : Fin 52) (hl : 6 ≤ b.val) (hb : b.val < 51) :
    IsMinor (MobiusPinwheel.graph 12) (chordGraph (51 + a) (b + a)) :=
  (normalized_mobius b hl hb).trans ⟨MinorModel.ofHom (rotate_chord_hom a 51 b)
    (rotate_injective a)⟩

private theorem chordGraph_comm (i j : Fin 52) : chordGraph i j = chordGraph j i := by
  unfold chordGraph pinwheelWithVaneChord
  rw [Sym2.eq_swap (a := vane i)]

private theorem mobius_of_ordered_vaneChord {i j : Fin 52} (h : i.val < j.val) :
    IsMinor (MobiusPinwheel.graph 12) (chordGraph i j) := by
  by_cases hd : 7 ≤ j.val - i.val
  · let b : Fin 52 := ⟨j.val - i.val - 1, by omega⟩
    have h₀ : (51 : Fin 52) + (i + 1) = i := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one]
      change (51 + (i.val + 1) % 52) % 52 = i.val
      omega
    have h₁ : b + (i + 1) = j := by
      apply Fin.ext
      simp only [b, Fin.val_add, Fin.val_one]
      omega
    simpa only [h₀, h₁] using shifted_mobius (i + 1) b (by dsimp [b]; omega) (by dsimp [b]; omega)
  · let b : Fin 52 := ⟨51 + i.val - j.val, by omega⟩
    have h₀ : (51 : Fin 52) + (j + 1) = j := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one]
      change (51 + (j.val + 1) % 52) % 52 = j.val
      omega
    have h₁ : b + (j + 1) = i := by
      apply Fin.ext
      simp only [b, Fin.val_add, Fin.val_one]
      omega
    rw [chordGraph_comm i j]
    simpa only [h₀, h₁] using shifted_mobius (j + 1) b (by dsimp [b]; omega) (by dsimp [b]; omega)

/-- Any extra edge between distinct vanes produces the twelve-rung
Möbius two-pinwheel used in the Figure 8 certificate. -/
theorem mobius_of_vaneChord (i j : AllVanes) (hij : i ≠ j) :
    IsMinor (MobiusPinwheel.graph 12) (pinwheelWithVaneChord AllVanes i j) := by
  have h : i.val.val ≠ j.val.val := fun he => hij (Subtype.ext (Fin.ext he))
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact mobius_of_ordered_vaneChord hlt
  · change IsMinor (MobiusPinwheel.graph 12) (chordGraph i.val j.val)
    rw [chordGraph_comm i.val j.val]
    exact mobius_of_ordered_vaneChord hgt

theorem hasK7Minor_of_united {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}
    {hubs : Fin 2 ↪ V} (M : FeasibleMould S hubs) (h : United M) : HasK7Minor G := by
  obtain ⟨i, j, hij, hm⟩ := exists_vaneChord_minor_of_united M h
  exact MobiusPinwheel.twelve_hasK7Minor.trans ((mobius_of_vaneChord i j hij).trans hm)

end Paper2.ExtNT2016
