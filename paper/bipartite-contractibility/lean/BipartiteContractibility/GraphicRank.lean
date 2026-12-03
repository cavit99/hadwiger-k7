import BipartiteContractibility.LabelledGraph
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

/-! Component counts under contraction in an edge-labelled multigraph. -/

namespace BipartiteContractibility.LabelledGraph

open Set

universe u v

variable {E : Type u} {V : Type v} (M : LabelledGraph E V)

private theorem reach_eq_of_steps_eq {X : Set E}
    (h : ∀ {a b : V}, M.step X a b → a = b) {a b : V}
    (hab : M.Reach X a b) : a = b := by
  induction hab with
  | rel _ _ hs => exact h hs
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def componentsEquivVertices {X : Set E}
    (h : ∀ {a b : V}, M.step X a b → a = b) :
    Quotient (M.componentSetoid X) ≃ V where
  toFun := Quotient.lift id (fun _ _ h' => M.reach_eq_of_steps_eq h h')
  invFun := Quotient.mk _
  left_inv q := Quotient.inductionOn q (fun _ => rfl)
  right_inv _ := rfl

theorem rank_eq_zero_of_steps_eq {X : Set E}
    (h : ∀ {a b : V}, M.step X a b → a = b) : M.rank X = 0 := by
  rw [rank, Nat.card_congr (M.componentsEquivVertices h), Nat.sub_self]

@[simp] theorem rank_empty : M.rank ∅ = 0 :=
  M.rank_eq_zero_of_steps_eq (fun ⟨_, h, _⟩ => h.elim)

/-- Identify the vertices of each component of the selected spanning subgraph. -/
def contract (X : Set E) : LabelledGraph E (Quotient (M.componentSetoid X)) where
  ends e := (M.ends e).map (fun p => (Quotient.mk _ p.1, Quotient.mk _ p.2))

private def componentMap {X Y : Set E} (h : X ⊆ Y) :
    Quotient (M.componentSetoid X) → Quotient (M.componentSetoid Y) :=
  Quotient.map id (fun _ _ h' => M.reach_mono h h')

private theorem componentMap_surjective {X Y : Set E} (h : X ⊆ Y) :
    Function.Surjective (M.componentMap h) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ a => exact ⟨Quotient.mk _ a, rfl⟩

private theorem contract_step_equality (X Y : Set E)
    {q r : Quotient (M.componentSetoid X)} (h : (M.contract X).step Y q r) :
    M.componentMap (subset_union_left (t := Y)) q =
      M.componentMap (subset_union_left (t := Y)) r := by
  obtain ⟨e, he, hs⟩ := h
  have eqv {a b : V} (hab : M.ends e = some (a,b)) :
      M.componentMap (subset_union_left (t := Y)) (Quotient.mk (M.componentSetoid X) a) =
        M.componentMap (subset_union_left (t := Y)) (Quotient.mk (M.componentSetoid X) b) :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, Or.inr he, Or.inl hab⟩)
  cases hend : M.ends e with
  | none => simp [contract, hend] at hs
  | some ab =>
    obtain ⟨a, b⟩ := ab
    simp only [contract, hend, Option.map_some, Option.some.injEq] at hs
    rcases hs with h | h
    · cases h
      exact eqv hend
    · cases h
      exact (eqv hend).symm

private theorem contract_reach_equality (X Y : Set E)
    {q r : Quotient (M.componentSetoid X)} (h : (M.contract X).Reach Y q r) :
    M.componentMap (subset_union_left (t := Y)) q =
      M.componentMap (subset_union_left (t := Y)) r := by
  induction h with
  | rel a b hs => exact M.contract_step_equality X Y hs
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem reach_contract (X Y : Set E) {a b : V} (h : M.Reach (X ∪ Y) a b) :
    (M.contract X).Reach Y (Quotient.mk _ a) (Quotient.mk _ b) := by
  induction h with
  | rel a b hs =>
    obtain ⟨e, he, hab⟩ := hs
    rcases he with he | he
    · have hq : Quotient.mk (M.componentSetoid X) a = Quotient.mk (M.componentSetoid X) b :=
        Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, he, hab⟩)
      rw [hq]
      exact .refl _
    · refine .rel _ _ ⟨e, he, ?_⟩
      rcases hab with h | h
      · exact Or.inl (by simp [contract, h])
      · exact Or.inr (by simp [contract, h])
  | refl a => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private def contractComponentsEquiv (X Y : Set E) :
    Quotient ((M.contract X).componentSetoid Y) ≃ Quotient (M.componentSetoid (X ∪ Y)) where
  toFun := Quotient.lift (M.componentMap subset_union_left)
    (fun _ _ h => M.contract_reach_equality X Y h)
  invFun := Quotient.map (Quotient.mk (M.componentSetoid X)) (fun _ _ h => M.reach_contract X Y h)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ q => induction q using Quotient.inductionOn with
      | _ a => rfl
  right_inv q := Quotient.inductionOn q (fun _ => rfl)

theorem components_card_le [Finite V] (X : Set E) :
    Nat.card (Quotient (M.componentSetoid X)) ≤ Nat.card V :=
  Nat.card_le_card_of_surjective _ Quotient.mk_surjective

theorem rank_union_contract [Finite V] (X Y : Set E) :
    M.rank (X ∪ Y) = M.rank X + (M.contract X).rank Y := by
  have h₁ := M.components_card_le X
  have h₂ := (M.contract X).components_card_le Y
  change _ ≤ Nat.card (Quotient (M.componentSetoid X)) at h₂
  have hc := Nat.card_congr (M.contractComponentsEquiv X Y)
  simp only [rank]
  rw [← hc]
  omega

/-- A connected, nonempty projection has rank one less than its order. -/
theorem rank_of_connected [Nonempty V] {X : Set E} (h : ∀ a b, M.Reach X a b) :
    M.rank X = Nat.card V - 1 := by
  letI : Subsingleton (Quotient (M.componentSetoid X)) :=
    ⟨fun x y => Quotient.inductionOn₂ x y (fun a b => Quotient.sound (h a b))⟩
  obtain ⟨a⟩ := ‹Nonempty V›
  let equiv : Quotient (M.componentSetoid X) ≃ Unit :=
    ⟨fun _ => (), fun _ => Quotient.mk _ a, fun _ => Subsingleton.elim _ _, fun _ => rfl⟩
  rw [rank, Nat.card_congr equiv, Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit]

theorem rank_mono [Finite V] {X Y : Set E} (h : X ⊆ Y) : M.rank X ≤ M.rank Y := by
  have := M.rank_union_contract X Y
  rw [union_eq_right.mpr h] at this
  omega

private def collapse [DecidableEq V] (a b x : V) : V := if x = a then b else x

private theorem reach_singleton_collapse [DecidableEq V] {e : E} {a b : V}
    (he : M.ends e = some (a,b)) (hab : a ≠ b) {x y : V} :
    M.Reach {e} x y ↔ collapse a b x = collapse a b y := by
  constructor
  · intro h
    induction h with
    | rel x y hs =>
      obtain ⟨f, hf, hs⟩ := hs
      have : f = e := mem_singleton_iff.mp hf
      subst f
      rw [he] at hs
      simp only [Option.some.injEq] at hs
      rcases hs with hs | hs
      · cases hs
        simp [collapse, hab.symm]
      · cases hs
        simp [collapse, hab.symm]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    have reach_collapse (z : V) : M.Reach {e} z (collapse a b z) := by
      by_cases hz : z = a
      · subst z
        simpa [collapse] using
          (Relation.EqvGen.rel a b ⟨e, mem_singleton e, Or.inl he⟩ : M.Reach {e} a b)
      · simpa [collapse, hz] using (Relation.EqvGen.refl z : M.Reach {e} z z)
    exact .trans _ _ _ (reach_collapse x) (h ▸ (.symm _ _ (reach_collapse y)))

private noncomputable def singletonComponentsEquiv {e : E} {a b : V}
    (he : M.ends e = some (a,b)) (hab : a ≠ b) :
    Quotient (M.componentSetoid {e}) ≃ {x : V // x ≠ a} := by
  classical
  let compat : ∀ x y : V, M.Reach {e} x y → collapse a b x = collapse a b y :=
    fun _ _ h => (M.reach_singleton_collapse he hab).mp h
  refine Equiv.ofBijective (Quotient.lift (fun x => (⟨collapse a b x, ?_⟩ :
    {x : V // x ≠ a})) (fun x y h => Subtype.ext (compat x y h))) ?_
  · by_cases hx : x = a
    · simp [collapse, hx, hab.symm]
    · simp [collapse, hx]
  · constructor
    · intro x y
      refine Quotient.inductionOn₂ x y (fun x y h => Quotient.sound ?_)
      apply (M.reach_singleton_collapse he hab).mpr
      exact congrArg Subtype.val h
    · rintro ⟨x, hx⟩
      refine ⟨Quotient.mk _ x, Subtype.ext ?_⟩
      change collapse a b x = x
      simp [collapse, hx]

theorem rank_singleton_of_ends [Finite V] {e : E} {a b : V}
    (he : M.ends e = some (a,b)) (hab : a ≠ b) : M.rank {e} = 1 := by
  classical
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite {x : V // x ≠ a}
  have hc := Nat.card_congr (Equiv.optionSubtypeNe a)
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at hc
  rw [rank, Nat.card_congr (M.singletonComponentsEquiv he hab)]
  omega

theorem rank_singleton_of_no_edge {e : E}
    (h : ∀ a b : V, M.ends e = some (a,b) → a = b) : M.rank {e} = 0 := by
  apply M.rank_eq_zero_of_steps_eq
  rintro a b ⟨f, hf, hab⟩
  have : f = e := mem_singleton_iff.mp hf
  subst f
  exact hab.elim (h a b) (fun h' => (h b a h').symm)

theorem rank_singleton_le [Finite V] (e : E) : M.rank {e} ≤ 1 := by
  by_cases h : ∀ a b : V, M.ends e = some (a,b) → a = b
  · simp [M.rank_singleton_of_no_edge h]
  · push_neg at h
    obtain ⟨a, b, he, hab⟩ := h
    simp [M.rank_singleton_of_ends he hab]


variable [Finite V]

theorem rank_le_ncard {X : Set E} (hX : X.Finite) : M.rank X ≤ X.ncard := by
  induction X, hX using Set.Finite.induction_on with
  | empty => simp
  | @insert e X he hX ih =>
    rw [Set.ncard_insert_of_not_mem he hX, ← singleton_union,
      union_comm, M.rank_union_contract]
    have h := (M.contract X).rank_singleton_le e
    omega

theorem rank_le_card [Finite E] (X : Set E) : M.rank X ≤ Nat.card X := by
  rw [Nat.card_coe_set_eq]
  exact M.rank_le_ncard (Set.toFinite X)

theorem spans_of_rank_eq {F X : Set E} (hFX : F ⊆ X) (hr : M.rank F = M.rank X) :
    M.Spans F X := by
  letI := Fintype.ofFinite (Quotient (M.componentSetoid F))
  letI := Fintype.ofFinite (Quotient (M.componentSetoid X))
  have h₁ := M.components_card_le F
  have h₂ := M.components_card_le X
  have hc : Nat.card (Quotient (M.componentSetoid F)) =
      Nat.card (Quotient (M.componentSetoid X)) := by
    unfold rank at hr
    omega
  have hinj : Function.Injective (M.componentMap hFX) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨M.componentMap_surjective hFX, by simpa only [Nat.card_eq_fintype_card] using hc⟩ |>.1
  intro u v huv
  exact Quotient.exact (hinj (Quotient.sound huv))

omit [Finite V] in
theorem rank_eq_of_spans {F X : Set E} (hFX : F ⊆ X) (hs : M.Spans F X) :
    M.rank F = M.rank X := by
  let equiv : Quotient (M.componentSetoid F) ≃ Quotient (M.componentSetoid X) :=
    Equiv.ofBijective (M.componentMap hFX)
      ⟨fun x y => Quotient.inductionOn₂ x y
        (fun _ _ h => Quotient.sound (hs (Quotient.exact h))), M.componentMap_surjective hFX⟩
  rw [rank, rank, Nat.card_congr equiv]

omit [Finite V] in
theorem spans_union_right {F X : Set E} (hs : M.Spans F X) (Y : Set E) :
    M.Spans (F ∪ Y) (X ∪ Y) := by
  intro u v h
  induction h with
  | rel a b h =>
    obtain ⟨e, he, hab⟩ := h
    rcases he with he | he
    · exact M.reach_mono subset_union_left (hs (.rel a b ⟨e, he, hab⟩))
    · exact .rel _ _ ⟨e, Or.inr he, hab⟩
  | refl a => exact .refl a
  | symm a b _ ih => exact .symm a b ih
  | trans a b c _ _ ih₁ ih₂ => exact .trans a b c ih₁ ih₂

omit [Finite V] in
theorem rank_union_eq_of_spans {F X : Set E} (hFX : F ⊆ X) (hs : M.Spans F X) (Y : Set E) :
    M.rank (F ∪ Y) = M.rank (X ∪ Y) :=
  M.rank_eq_of_spans (union_subset_union_left Y hFX) (M.spans_union_right hs Y)

omit [Finite V] in
theorem Forest.ncard_eq {M : LabelledGraph E V} {X : Set E} (h : M.Forest X) :
    X.ncard = M.rank X := by
  simpa only [Forest, Nat.card_coe_set_eq] using h

omit [Finite V] in
theorem forest_iff_ncard {X : Set E} : M.Forest X ↔ X.ncard = M.rank X := by
  simp only [Forest, Nat.card_coe_set_eq]

theorem Forest.mono [Finite E] {M : LabelledGraph E V} {F X : Set E}
    (h : M.Forest X) (hFX : F ⊆ X) : M.Forest F := by
  rw [M.forest_iff_ncard]
  have h₁ := M.rank_le_ncard (Set.toFinite F)
  have h₂ := (M.contract F).rank_le_ncard (Set.toFinite (X \ F))
  have h₃ := M.rank_union_contract F (X \ F)
  rw [union_comm, diff_union_of_subset hFX] at h₃
  have h₄ := ncard_diff hFX
  have h₅ := ncard_le_ncard hFX
  have h₆ := h.ncard_eq
  omega

theorem forest_union_of_contract [Finite E] {F Y : Set E}
    (hF : M.Forest F) (hY : (M.contract F).Forest Y) (hd : Disjoint F Y) :
    M.Forest (F ∪ Y) := by
  rw [M.forest_iff_ncard, M.rank_union_contract, Set.ncard_union_eq hd, hF.ncard_eq, hY.ncard_eq]

omit [Finite V] in
@[simp] theorem forest_empty : M.Forest ∅ :=
  M.forest_iff_ncard.mpr (by simp)

theorem rank_insert {e : E} (X : Set E) :
    M.rank (insert e X) = M.rank X + (M.contract X).rank {e} := by
  rw [← singleton_union, union_comm, rank_union_contract]

theorem rank_insert_eq_add_one {e : E} {X : Set E} {a b : V}
    (he : M.ends e = some (a,b)) (h : ¬ M.Reach X a b) :
    M.rank (insert e X) = M.rank X + 1 := by
  rw [M.rank_insert, Nat.add_left_cancel_iff]
  apply (M.contract X).rank_singleton_of_ends (a := Quotient.mk _ a) (b := Quotient.mk _ b)
  · simp [contract, he]
  · exact fun hh => h (Quotient.exact hh)

/-- The rank definition of a forest agrees with absence of labelled cycles:
every selected label is an actual edge, and deleting it separates its ends. -/
theorem forest_iff_edge_deletion [Finite E] {X : Set E} :
    M.Forest X ↔ ∀ e ∈ X, ∃ a b : V, M.ends e = some (a,b) ∧
      ¬ M.Reach (X \ {e}) a b := by
  constructor
  · intro h e he
    have hsub : X \ {e} ⊆ X := diff_subset
    have hF := h.mono hsub
    have hXe : insert e (X \ {e}) = X :=
      insert_diff_singleton.trans (insert_eq_of_mem he)
    have hcard := Set.ncard_insert_of_not_mem (show e ∉ X \ {e} by simp)
    rw [hXe, h.ncard_eq, hF.ncard_eq] at hcard
    have hr := M.rank_insert (e := e) (X \ {e})
    rw [hXe] at hr
    rw [hr] at hcard
    have hne : ¬ ∀ a b : Quotient (M.componentSetoid (X \ {e})),
        (M.contract (X \ {e})).ends e = some (a,b) → a = b := by
      intro hl
      rw [(M.contract (X \ {e})).rank_singleton_of_no_edge hl] at hcard
      omega
    cases he' : M.ends e with
    | none => exact (hne (by simp [contract, he'])).elim
    | some ab =>
      obtain ⟨a,b⟩ := ab
      refine ⟨a,b,rfl,?_⟩
      intro hab
      apply hne
      have hh : Quotient.mk (M.componentSetoid (X \ {e})) a =
          Quotient.mk (M.componentSetoid (X \ {e})) b := Quotient.sound hab
      intro c d hd
      have hd' : some (Quotient.mk (M.componentSetoid (X \ {e})) a,
          Quotient.mk (M.componentSetoid (X \ {e})) b) = some (c,d) := by
        simpa [contract, he'] using hd
      obtain ⟨hc, hd⟩ := Prod.mk.inj (Option.some.inj hd')
      rw [← hc, ← hd, hh]
  · intro h
    induction X, (Set.toFinite X) using Set.Finite.induction_on with
    | empty => exact M.forest_empty
    | @insert e X he hX ih =>
      have hF : M.Forest X := ih (fun f hf => by
        obtain ⟨a,b,hab,hreach⟩ := h f (mem_insert_of_mem e hf)
        exact ⟨a,b,hab,fun hh => hreach (M.reach_mono (diff_subset_diff_left (subset_insert e X)) hh)⟩)
      obtain ⟨a,b,hab,hreach⟩ := h e (mem_insert e X)
      have hdel : insert e X \ {e} = X := by
        ext x
        simp [or_and_right]
        exact fun hx heq => he (heq ▸ hx)
      rw [hdel] at hreach
      rw [M.forest_iff_ncard, Set.ncard_insert_of_not_mem he hX, hF.ncard_eq,
        M.rank_insert_eq_add_one hab hreach]

end BipartiteContractibility.LabelledGraph
