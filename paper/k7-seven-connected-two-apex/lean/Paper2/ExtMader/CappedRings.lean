module

public import Paper2.ExtMader.Icosahedron
public import Paper2.Join

/-! The graph operation which adds a pentagonal ring to a capped cylinder. -/

@[expose] public section

namespace Paper2.ExtMader

open Set SimpleGraph

/-- A graph with a marked pole and five specified neighbours. -/
structure CappedGraph where
  Vertex : Type
  finite : Finite Vertex
  graph : SimpleGraph Vertex
  pole : Vertex
  rim : Fin 5 ↪ ↥({pole} : Set Vertex)ᶜ
  pole_neighbors : graph.neighborSet pole = range (Subtype.val ∘ rim)

instance (H : CappedGraph) : Finite H.Vertex := H.finite

/-- The pentagonal ring. -/
def pentagon : SimpleGraph (Fin 5) where
  Adj a b := a + 1 = b ∨ b + 1 = a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel pentagon.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private theorem pentagon_twoConnected : IsKConnected 2 pentagon := by
  classical
  refine ⟨by simp, ?_⟩
  have check : ∀ A B : Finset (Fin 5), A.Nonempty → B.Nonempty → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, ¬ pentagon.Adj a b) → 2 ≤ (A ∪ B)ᶜ.card := by decide +kernel
  intro A B ha hb hd he
  have h := check (toFinite A).toFinset (toFinite B).toFinset
    (by simpa using ha) (by simpa using hb) (by simpa using hd) (by simpa using he)
  have heq : ↑(((toFinite A).toFinset ∪ (toFinite B).toFinset)ᶜ) = (A ∪ B)ᶜ := by
    ext x
    simp
  rw [← heq]
  exact_mod_cast h

variable (H : CappedGraph)

abbrev CappedGraph.Old := ↥({H.pole} : Set H.Vertex)ᶜ

/-- The right half of the expansion is a pentagonal wheel. The old rim is
joined to it by the two matchings of a triangulated pentagonal band. -/
def CappedGraph.growGraph : SimpleGraph (H.Old ⊕ Option (Fin 5)) where
  Adj x y := match x, y with
    | .inl a, .inl b => H.graph.Adj a.1 b.1
    | .inl a, .inr (some b) => a = H.rim b ∨ a = H.rim (b + 1)
    | .inr (some b), .inl a => a = H.rim b ∨ a = H.rim (b + 1)
    | .inr (some a), .inr (some b) => pentagon.Adj a b
    | .inr none, .inr (some _) => True
    | .inr (some _), .inr none => True
    | _, _ => False
  symm := by
    constructor
    intro x y
    rcases x with x | (_ | x) <;> rcases y with y | (_ | y) <;>
      first | exact id | exact H.graph.adj_symm | exact pentagon.adj_symm
  loopless := by
    constructor
    rintro (x | (_ | x))
    · exact H.graph.irrefl
    · exact id
    · exact pentagon.irrefl

/-- Insert a new ring in place of the marked pole, keeping a pole at the end. -/
def CappedGraph.grow : CappedGraph where
  Vertex := H.Old ⊕ Option (Fin 5)
  finite := inferInstance
  graph := H.growGraph
  pole := .inr none
  rim := ⟨fun i => ⟨.inr (some i), by simp⟩, by
    intro i j h
    have he := congrArg Subtype.val h
    simpa only [Sum.inr.injEq, Option.some.injEq] using he⟩
  pole_neighbors := by
    ext x
    rcases x with x | (_ | x)
    · simp [neighborSet, growGraph]
    · simp [neighborSet, growGraph]
    · exact ⟨fun _ => ⟨x, rfl⟩, fun _ => trivial⟩

private theorem ncard_sum_partition {α β : Type} [Finite α] [Finite β] (S : Set (α ⊕ β)) :
    S.ncard = (Sum.inl ⁻¹' S).ncard + (Sum.inr ⁻¹' S).ncard := by
  have hS : S = Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' (Sum.inr ⁻¹' S) := by
    ext x
    cases x <;> simp
  have hd : Disjoint (Sum.inl '' (Sum.inl ⁻¹' S)) (Sum.inr '' (Sum.inr ⁻¹' S)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
    cases h
  conv_lhs => rw [hS]
  rw [Set.ncard_union_eq hd, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

private theorem ncard_pole_partition {α : Type} [Finite α] (S : Set (Option α)) (h : none ∈ S) :
    S.ncard = 1 + (some ⁻¹' S).ncard := by
  have hS : S = {none} ∪ some '' (some ⁻¹' S) := by
    ext x
    cases x <;> simp [h]
  have hd : Disjoint ({none} : Set (Option α)) (some '' (some ⁻¹' S)) := by
    rw [Set.disjoint_left]
    rintro _ rfl ⟨a, _, h⟩
    cases h
  conv_lhs => rw [hS]
  rw [Set.ncard_union_eq hd, Set.ncard_singleton, Set.ncard_image_of_injective _ (Option.some_injective _)]

private theorem set5_pair_survives (S : Set (H.Old ⊕ Option (Fin 5))) (hS : S.ncard < 5) :
    ∃ i, Sum.inl (H.rim i) ∉ S ∧ Sum.inr (some i) ∉ S := by
  classical
  by_contra! he
  let f (i : Fin 5) : S :=
    if h : Sum.inl (H.rim i) ∈ S then ⟨_, h⟩ else ⟨Sum.inr (some i), he i h⟩
  have hf : Function.Injective f := by
    intro i j h
    have h' := congrArg Subtype.val h
    by_cases hi : Sum.inl (H.rim i) ∈ S <;> by_cases hj : Sum.inl (H.rim j) ∈ S <;>
      simp [f, hi, hj] at h'
    · exact h'
    · exact h'
  have hc : 5 ≤ S.ncard := by simpa using Nat.card_le_card_of_injective f hf
  omega

private theorem CappedGraph.grow_order : order H.grow.Vertex = order H.Vertex + 5 := by
  change Nat.card (H.Old ⊕ Option (Fin 5)) = _
  have ho : Nat.card (Option (Fin 5)) = 6 := by simp [Nat.card_eq_fintype_card]
  have hold : Nat.card H.Old = Nat.card H.Vertex - 1 := by
    change (({H.pole} : Set H.Vertex)ᶜ).ncard = _
    rw [Set.ncard_compl, Set.ncard_singleton]
  rw [Nat.card_sum, ho, hold]
  change Nat.card H.Vertex - 1 + 6 = Nat.card H.Vertex + 5
  have hpos : 0 < Nat.card H.Vertex := by have : Nonempty H.Vertex := ⟨H.pole⟩; exact Nat.card_pos
  omega

/-- Replacing a degree-five pole by the capped pentagonal band preserves five-connectivity. -/
theorem CappedGraph.grow_fiveConnected (hH : IsKConnected 5 H.graph) : IsKConnected 5 H.grow.graph := by
  classical
  refine ⟨by rw [grow_order]; have := hH.1; omega, ?_⟩
  let G := H.growGraph
  have oldFour : IsKConnected 4 (delete H.graph {H.pole}) := by
    simpa using hH.delete (S := {H.pole}) (by simp)
  have ruledOut (A B : Set (H.Old ⊕ Option (Fin 5))) (hb : B.Nonempty) (hd : Disjoint A B)
      (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (hS : (A ∪ B)ᶜ.ncard < 5)
      (i : Fin 5) (hia : Sum.inl (H.rim i) ∈ A) (hir : Sum.inr (some i) ∈ A) : False := by
    let S := (A ∪ B)ᶜ
    let LA := Sum.inl ⁻¹' A
    let LB := Sum.inl ⁻¹' B
    let LS := Sum.inl ⁻¹' S
    let RS := Sum.inr ⁻¹' S
    have hsplit : S.ncard = LS.ncard + RS.ncard := ncard_sum_partition S
    have hLA : LA.Nonempty := ⟨H.rim i, hia⟩
    have hAB : Disjoint LA LB := hd.preimage _
    have hNo : ∀ a ∈ LA, ∀ b ∈ LB, ¬ (delete H.graph {H.pole}).Adj a b :=
      fun _ ha _ hb h => hsep _ ha _ hb h
    have oldExcluded (hy : LB.Nonempty) : False := by
      have h4 : 4 ≤ LS.ncard := oldFour.2 LA LB hLA hy hAB hNo
      have h0 : RS.ncard = 0 := by change S.ncard < 5 at hS; omega
      have hR0 : RS = ∅ := (ncard_eq_zero (toFinite RS)).1 h0
      have hnone : Sum.inr (none : Option (Fin 5)) ∈ A := by
        have hmem : Sum.inr (none : Option (Fin 5)) ∈ A ∪ B := by
          by_contra hn
          have : none ∈ RS := hn
          simp [hR0] at this
        exact hmem.resolve_right (fun hb => hsep _ hir _ hb trivial)
      have hRight (j : Fin 5) : Sum.inr (some j) ∈ A := by
        have hmem : Sum.inr (some j) ∈ A ∪ B := by
          by_contra hn
          have : some j ∈ RS := hn
          simp [hR0] at this
        exact hmem.resolve_right (fun hb => hsep _ hnone _ hb trivial)
      let X : Set H.Vertex := insert H.pole (Subtype.val '' LA)
      let Y : Set H.Vertex := Subtype.val '' LB
      have hXY : Disjoint X Y := by
        rw [Set.disjoint_left]
        rintro x (rfl | ⟨a, ha, rfl⟩) ⟨b, hb, he⟩
        · exact b.2 he
        · exact Set.disjoint_left.1 hAB ha (Subtype.ext he ▸ hb)
      have hn := hH.2 X Y ⟨H.pole, Or.inl rfl⟩ (hy.image _) hXY (by
        rintro x (rfl | ⟨a, ha, rfl⟩) y ⟨b, hb, rfl⟩ hadj
        · have hh : b.1 ∈ range (Subtype.val ∘ H.rim) := H.pole_neighbors ▸ hadj
          obtain ⟨j, hj⟩ := hh
          exact hsep _ (hRight j) _ hb (Or.inl (Subtype.ext hj.symm))
        · exact hNo a ha b hb hadj)
      have he : (X ∪ Y)ᶜ = Subtype.val '' LS := by
        ext x
        by_cases hx : x = H.pole
        · subst x
          constructor
          · exact fun h => (h (Or.inl (Or.inl rfl))).elim
          · rintro ⟨v, _, he⟩
            exact (v.2 he).elim
        · let z : H.Old := ⟨x, hx⟩
          have h (Q : Set H.Old) : x ∈ Subtype.val '' Q ↔ z ∈ Q := by
            constructor
            · rintro ⟨u, hu, he⟩
              exact (show u = z from Subtype.ext he) ▸ hu
            · exact fun hz => ⟨z, hz, rfl⟩
          simp only [X, Y, mem_compl_iff, mem_union, mem_insert_iff, hx, false_or, h]
          rfl
      rw [he, Set.ncard_image_of_injective _ Subtype.val_injective] at hn
      change S.ncard < 5 at hS
      omega
    have hOld (x : H.Old) : Sum.inl x ∉ B := fun hx => oldExcluded ⟨x, hx⟩
    obtain ⟨b | (_ | j), hb⟩ := hb
    · exact hOld b hb
    · exact hsep _ hir _ hb trivial
    · have hP : Sum.inr (none : Option (Fin 5)) ∈ S := by
        rintro (ha | hb')
        · exact hsep _ ha _ hb trivial
        · exact hsep _ hir _ hb' trivial
      let A' : Set (Fin 5) := (Sum.inr ∘ some) ⁻¹' A
      let B' : Set (Fin 5) := (Sum.inr ∘ some) ⁻¹' B
      have h2 : 2 ≤ (some ⁻¹' RS).ncard := pentagon_twoConnected.2 A' B' ⟨i, hir⟩ ⟨j, hb⟩
        (hd.preimage _) (fun _ ha _ hb h => hsep _ ha _ hb h)
      have h3 : RS.ncard = 1 + (some ⁻¹' RS).ncard := ncard_pole_partition RS hP
      have inLS (k : Fin 5) (hk : k = j ∨ k = j + 1) : H.rim k ∈ LS := by
        rintro (ha | hbr)
        · exact hsep _ ha _ hb (hk.imp (congrArg H.rim) (congrArg H.rim))
        · exact hOld _ hbr
      have hsub : ({H.rim j, H.rim (j + 1)} : Set H.Old) ⊆ LS := by
        rintro _ (rfl | rfl)
        · exact inLS j (Or.inl rfl)
        · exact inLS (j + 1) (Or.inr rfl)
      have hne : j ≠ j + 1 := by exact (show ∀ j : Fin 5, j ≠ j + 1 by decide) j
      have hold2 := Set.ncard_le_ncard hsub
      rw [Set.ncard_pair (H.rim.injective.ne hne)] at hold2
      change S.ncard < 5 at hS
      omega
  intro A B ha hb hd hsep
  change (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) at hsep
  by_contra! hS
  obtain ⟨i, hi, hj⟩ := set5_pair_survives H _ hS
  have hc (x : H.Old ⊕ Option (Fin 5)) (hx : x ∉ (A ∪ B)ᶜ) : x ∈ A ∪ B := Classical.not_not.mp hx
  rcases hc _ hi with hi | hi <;> rcases hc _ hj with hj | hj
  · exact ruledOut A B hb hd hsep hS i hi hj
  · exact hsep _ hi _ hj (Or.inl rfl)
  · exact hsep _ hj _ hi (Or.inl rfl)
  · exact ruledOut B A ha hd.symm (fun b hb' a ha' h => hsep a ha' b hb' h.symm)
      ((congrArg (fun T : Set H.grow.Vertex => Tᶜ.ncard < 5) (union_comm A B)) ▸ hS) i hi hj

def icosahedronRim (i : Fin 5) : Fin 12 := ⟨6 + i.val, by omega⟩

def icosahedronCap : CappedGraph where
  Vertex := Fin 12
  finite := inferInstance
  graph := icosahedron
  pole := 11
  rim := ⟨fun i => ⟨icosahedronRim i, (show ∀ i, icosahedronRim i ≠ 11 by decide) i⟩, by
    intro i j h
    have h' := congrArg (fun x => x.1.val) h
    apply Fin.ext
    exact Nat.add_left_cancel h'⟩
  pole_neighbors := by
    have h : ∀ v : Fin 12, icosahedron.Adj 11 v ↔ ∃ i, icosahedronRim i = v := by decide
    exact Set.ext h

/-- The icosahedron with `k` extra pentagonal rings between its caps. -/
def cappedRings : ℕ → CappedGraph
  | 0 => icosahedronCap
  | k + 1 => (cappedRings k).grow

theorem cappedRings_fiveConnected (k : ℕ) : IsKConnected 5 (cappedRings k).graph := by
  induction k with
  | zero => exact icosahedron_fiveConnected
  | succ k ih => exact (cappedRings k).grow_fiveConnected ih

theorem cappedRings_order (k : ℕ) : order (cappedRings k).Vertex = 5 * k + 12 := by
  induction k with
  | zero => exact Nat.card_fin 12
  | succ k ih =>
    change order (cappedRings k).grow.Vertex = _
    rw [CappedGraph.grow_order, ih]
    omega

theorem cappedRings_join_sevenConnected (k : ℕ) :
    IsSevenConnected (joinTwo (cappedRings k).graph) := joinTwo_connected (cappedRings_fiveConnected k)

theorem cappedRings_join_order (k : ℕ) : order (Fin 2 ⊕ (cappedRings k).Vertex) = 5 * k + 14 := by
  rw [order, Nat.card_sum, Nat.card_fin]
  have h := cappedRings_order k
  change Nat.card (cappedRings k).Vertex = _ at h
  omega

end Paper2.ExtMader
