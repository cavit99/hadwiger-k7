module

public import Paper2.ExtremeTriple
public import Paper2.CapSociety
public import Paper2.Join

@[expose] public section

namespace Paper2

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {q n t : ℕ}
variable {D : RailDecomp G q (n + 1)} {a b : Fin (n + 1)}

namespace RailDecomp

/-- The actual end portals of a path component, with the left end
listed in reverse rail order. -/
def stripEnd (D : RailDecomp G q (n + 1)) (a b : Fin (n + 1)) (ρ : Fin t → Fin q) :
    Fin t ⊕ Fin t → V
  | .inl i => D.contact a (ρ i.rev)
  | .inr i => D.contact b (ρ i)

theorem stripEnd_mem {hab : a ≤ b} (ρ : Fin t → Fin q) (i : Fin t ⊕ Fin t) :
    D.stripEnd a b ρ i ∈ D.advancingSectionVertices hab ρ := by
  rcases i with i | i
  · exact D.rail_in_advancingSection hab ρ i.rev (D.route hab (ρ i.rev)).start_mem_support
  · exact D.rail_in_advancingSection hab ρ i (D.route hab (ρ i)).end_mem_support

theorem stripEnd_range {hab : a ≤ b} (ρ : Fin t → Fin q) (inj : Function.Injective ρ)
    (advancing : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i)) :
    range (D.stripEnd a b ρ) = (D.asSectionRailBoundary hab ρ inj advancing).portals := by
  ext x
  constructor
  · rintro ⟨i | i, rfl⟩
    · exact Or.inl ⟨i.rev, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨.inl i.rev, ?_⟩
      change D.stripEnd a b ρ (.inl i.rev) = D.contact a (ρ i)
      simp [stripEnd]
    · exact ⟨.inr i, rfl⟩

theorem stripEnd_injective {hab : a ≤ b} (ρ : Fin t ↪ Fin q)
    (moving : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i)) :
    Function.Injective (D.stripEnd a b ρ) := by
  have caps (i j : Fin t) (he : D.contact a (ρ i) = D.contact b (ρ j)) : False := by
    by_cases hij : i = j
    · exact moving i (hij.symm ▸ he)
    · have hm : D.contact a (ρ i) ∈ (D.route hab (ρ j)).support := by
        rw [he]
        exact (D.route hab (ρ j)).end_mem_support
      exact Set.disjoint_left.1 (D.route_disjoint hab hab (ρ.injective.ne hij))
        (D.route hab (ρ i)).start_mem_support hm
  intro i j he
  rcases i with i | i <;> rcases j with j | j
  · exact congrArg Sum.inl (Fin.rev_injective (ρ.injective (D.contact_injective a he)))
  · exact (caps i.rev j he).elim
  · exact (caps j.rev i he.symm).elim
  · exact congrArg Sum.inr (ρ.injective (D.contact_injective b he))

/-- The exterior is the induced graph after removing the strict
interior of the strip from the graph with the three marked apices
deleted. The end portals and the possible extra stationary vertex
remain in the exterior. -/
def stripOutside (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)}
    (hab : a ≤ b) (ρ : Fin t → Fin q) (A : Set V) : Set ↥Aᶜ :=
  {x | x.val ∉ D.advancingSectionVertices hab ρ \ range (D.stripEnd a b ρ)}

/-- The exterior boundary lists the two ends followed by every
stationary attachment that survives deletion of the marked triple. -/
noncomputable def stripSociety [Finite V] (D : RailDecomp G q (n + 1))
    {a b : Fin (n + 1)} (hab : a ≤ b) (ρ : Fin t ↪ Fin q) (A : Set V)
    (moving : ∀ i, ¬ D.Stationary (ρ i))
    (advances : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (hA : A ⊆ D.stationaryVertices) :
    DiscSociety ((delete G A).induce (D.stripOutside hab ρ A))
      (t + t + (D.advancingSectionStationary hab ρ \ A).ncard) := by
  classical
  let E := D.advancingSectionStationary hab ρ \ A
  let outside := D.stripOutside hab ρ A
  let ord : Fin (t + t + E.ncard) ≃ (Fin t ⊕ Fin t) ⊕ E :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm
      (Finite.equivFinOfCardEq (Nat.card_coe_set_eq E)).symm)
  have hd : Disjoint (D.advancingSectionVertices hab ρ) D.stationaryVertices :=
    D.advancingSectionVertices_avoids_stationary hab ρ moving
  let endV (i : Fin t ⊕ Fin t) : outside :=
    ⟨⟨D.stripEnd a b ρ i, fun hx => Set.disjoint_left.1 hd (D.stripEnd_mem ρ i) (hA hx)⟩,
      fun h => h.2 ⟨i, rfl⟩⟩
  let extraV (v : E) : outside :=
    ⟨⟨v.val, v.property.2⟩, fun h => Set.disjoint_left.1 hd h.1
      (D.advancingSectionStationary_subset hab ρ v.property.1)⟩
  let point := Sum.elim endV extraV
  refine ⟨⟨point ∘ ord, ?_⟩⟩
  apply Function.Injective.comp _ ord.injective
  intro i j he
  have eq := congrArg (fun x : outside => x.val.val) he
  rcases i with i | i <;> rcases j with j | j
  · exact congrArg Sum.inl (D.stripEnd_injective (hab := hab) ρ advances eq)
  · change D.stripEnd a b ρ i = j.val at eq
    exact (Set.disjoint_left.1 hd (D.stripEnd_mem ρ i)
      (eq.symm ▸ D.advancingSectionStationary_subset hab ρ j.property.1)).elim
  · change i.val = D.stripEnd a b ρ j at eq
    exact (Set.disjoint_left.1 hd (D.stripEnd_mem ρ j)
      (eq ▸ D.advancingSectionStationary_subset hab ρ i.property.1)).elim
  · exact congrArg Sum.inr (Subtype.ext eq)

/-- The exterior society has a literal boundary set, independent of the
chosen enumeration of the surviving stationary attachment. -/
theorem stripSociety_boundary [Finite V] {hab : a ≤ b} (ρ : Fin t ↪ Fin q) (A : Set V)
    (moving : ∀ i, ¬ D.Stationary (ρ i)) (advances : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (hA : A ⊆ D.stationaryVertices) (x : D.stripOutside hab ρ A) :
    x ∈ range (D.stripSociety hab ρ A moving advances hA).boundary ↔
      x.val.val ∈ range (D.stripEnd a b ρ) ∪ (D.advancingSectionStationary hab ρ \ A) := by
  classical
  let E := D.advancingSectionStationary hab ρ \ A
  let ord : Fin (t + t + E.ncard) ≃ (Fin t ⊕ Fin t) ⊕ E :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm
      (Finite.equivFinOfCardEq (Nat.card_coe_set_eq E)).symm)
  have val (i : Fin (t + t + E.ncard)) :
      ((D.stripSociety hab ρ A moving advances hA).boundary i).val.val =
        (Sum.elim (D.stripEnd a b ρ) Subtype.val (ord i)) := by
    unfold stripSociety
    change ((Sum.elim _ _ (ord i) : D.stripOutside hab ρ A)).val.val =
      Sum.elim (D.stripEnd a b ρ) Subtype.val (ord i)
    cases ord i <;> rfl
  constructor
  · rintro ⟨i, rfl⟩
    rw [val]
    cases h : ord i with
    | inl p => exact Or.inl ⟨p, rfl⟩
    | inr p => exact Or.inr p.2
  · rintro (⟨p, hp⟩ | hp)
    · refine ⟨ord.symm (.inl p), Subtype.ext (Subtype.ext ?_)⟩
      rw [val, ord.apply_symm_apply]
      exact hp
    · refine ⟨ord.symm (.inr ⟨x.val.val, hp⟩), Subtype.ext (Subtype.ext ?_)⟩
      rw [val, ord.apply_symm_apply]
      rfl

theorem stripSociety_portal_point [Finite V] {hab : a ≤ b} (ρ : Fin t ↪ Fin q) (A : Set V)
    (moving : ∀ i, ¬ D.Stationary (ρ i)) (advances : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (hA : A ⊆ D.stationaryVertices) (i : Fin (t + t)) :
    ((D.stripSociety hab ρ A moving advances hA).boundary (finSumFinEquiv (.inl i))).val.val =
      D.stripEnd a b ρ (finSumFinEquiv.symm i) := by
  classical
  unfold stripSociety
  simp only [Function.Embedding.coeFn_mk, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem stripSociety_extra_point [Finite V] {hab : a ≤ b} (ρ : Fin t ↪ Fin q) (A : Set V)
    (moving : ∀ i, ¬ D.Stationary (ρ i)) (advances : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (hA : A ⊆ D.stationaryVertices) (i : Fin (D.advancingSectionStationary hab ρ \ A).ncard) :
    ((D.stripSociety hab ρ A moving advances hA).boundary (finSumFinEquiv (.inr i))).val.val ∈
      D.advancingSectionStationary hab ρ \ A := by
  classical
  unfold stripSociety
  simp only [Function.Embedding.coeFn_mk, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact ((Finite.equivFinOfCardEq (Nat.card_coe_set_eq
    (D.advancingSectionStationary hab ρ \ A))).symm i).property

/-- The actual strip exterior inherits relative four-connectivity after
deleting its literal marked triple. -/
theorem stripSociety_fourConnected [Finite V] {hab : a ≤ b} (ρ : Fin t ↪ Fin q) (ht : 2 ≤ t)
    (A : Set V) (hG : IsSevenConnected G) (hsize : A.ncard = 3)
    (moving : ∀ i, ¬ D.Stationary (ρ i)) (advances : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (hA : A ⊆ D.stationaryVertices)
    (closed : ∀ i r, D.BridgeAdjacent hab (ρ i) r → r ∈ range ρ ∨ D.Stationary r) :
    (D.stripSociety hab ρ A moving advances hA).FourConnected := by
  have h₄ : IsKConnected 4 (delete G A) := by
    have H := IsKConnected.delete hG (show A.ncard ≤ 7 by omega)
    rw [hsize] at H
    exact H
  apply DiscSociety.fourConnected_of_exterior h₄
  · omega
  · intro x y hx ed hy
    have port : y.val ∉ (D.asSectionRailBoundary hab ρ ρ.injective advances).portals := by
      rw [← D.stripEnd_range ρ ρ.injective advances]
      exact hy.2
    have h := D.advancingSection_closed hab ρ ρ.injective advances closed hy.1 port
      (show G.Adj y.val x.val.val from ed.symm)
    apply hx
    apply (D.stripSociety_boundary ρ A moving advances hA x).mpr
    rcases h with h | h
    · exact Or.inl (by_contra (fun hn => x.property ⟨h, hn⟩))
    · exact Or.inr ⟨h, x.val.property⟩

/-- The exterior boundary has at most one surviving stationary
attachment besides its two portals. -/
theorem strip_extra_stationary_ncard_le_one [Finite V] {hab : a ≤ b}
    (ρ : Fin t → Fin q) (A : Set V) (hsize : A.ncard = 3)
    (hA : A ⊆ D.advancingSectionStationary hab ρ)
    (hS : (D.advancingSectionStationary hab ρ).ncard ≤ 4) :
    (D.advancingSectionStationary hab ρ \ A).ncard ≤ 1 := by
  rw [ncard_sdiff hA, hsize]
  omega

/-- Apply the published cross theorem to the actual complementary
graph of the strip after deleting its marked triple. -/
theorem stripSociety_rural_or_cross [Finite V] (input : KNTWbdtw_2_5) {hab : a ≤ b}
    (ρ : Fin t ↪ Fin q) (ht : 2 ≤ t)
    (A : Set V) (hG : IsSevenConnected G) (hsize : A.ncard = 3)
    (moving : ∀ i, ¬ D.Stationary (ρ i)) (advances : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (hA : A ⊆ D.stationaryVertices)
    (closed : ∀ i r, D.BridgeAdjacent hab (ρ i) r → r ∈ range ρ ∨ D.Stationary r) :
    let S := D.stripSociety hab ρ A moving advances hA
    S.Rural ∨ S.HasCross :=
  input _ (D.stripSociety_fourConnected ρ ht A hG hsize moving advances hA closed)

end RailDecomp

end Paper2
