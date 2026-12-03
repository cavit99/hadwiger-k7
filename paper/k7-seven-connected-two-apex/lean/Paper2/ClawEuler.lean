module

public import Paper2.ClawCounting
public import Paper2.External

/-! The two Euler bounds for the actual fan graphs of a claw page. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set

namespace ClawAugmentation

variable {W : Type} (J : SimpleGraph W) (ends : Set W)

/-- Add a vertex adjacent to the specified vertices of a graph. -/
def exteriorFan : SimpleGraph (W ⊕ Unit) where
  Adj
    | .inl x, .inl y => J.Adj x y
    | .inr _, .inr _ => False
    | .inl x, .inr _ => x ∈ ends
    | .inr _, .inl x => x ∈ ends
  symm := ⟨by rintro (_ | _) (_ | _) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (_ | _) h <;> first | exact J.irrefl h | exact h⟩

theorem exteriorFan_edge_count [Finite W] :
    edgeCount (exteriorFan J ends) = edgeCount J + ends.ncard := by
  let e : W → Sym2 (W ⊕ Unit) := fun x => s(.inl x,.inr ())
  have hinj : Function.Injective e := by
    intro x y h
    rcases Sym2.eq_iff.mp h with he | he
    · exact Sum.inl_injective he.1
    · cases he.1
  have hdisj : Disjoint (Sym2.map (Sum.inl : W → W ⊕ Unit) '' J.edgeSet) (e '' ends) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨p, _, rfl⟩ ⟨x, _, h⟩
    induction p using Sym2.inductionOn with
    | _ u v =>
      rcases Sym2.eq_iff.mp h with h | h
      · cases h.2
      · cases h.2
  have hset : (exteriorFan J ends).edgeSet = Sym2.map Sum.inl '' J.edgeSet ∪ e '' ends := by
    ext a
    induction a using Sym2.inductionOn with
    | _ x y =>
      constructor
      · cases x with
        | inl x =>
          cases y with
          | inl y => exact fun h => Or.inl ⟨s(x,y), h, rfl⟩
          | inr y => exact fun h => Or.inr ⟨x, h, by cases y; rfl⟩
        | inr x =>
          cases y with
          | inl y => exact fun h => Or.inr ⟨y, h, by cases x; exact Sym2.eq_swap⟩
          | inr y => exact False.elim
      · rintro (⟨p, hp, h⟩ | ⟨u, hu, h⟩)
        · induction p using Sym2.inductionOn with
          | _ u v =>
            have hh : Sym2.map Sum.inl s(u,v) ∈ (exteriorFan J ends).edgeSet := hp
            exact h ▸ hh
        · have hh : e u ∈ (exteriorFan J ends).edgeSet := hu
          exact h ▸ hh
  rw [edgeCount, hset, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    Set.ncard_image_of_injective _ hinj]
  rfl

theorem exteriorFan_mono {J' : SimpleGraph W} {ends' : Set W} (hJ : J' ≤ J) (he : ends' ⊆ ends) :
    exteriorFan J' ends' ≤ exteriorFan J ends := by
  rintro (_ | _) (_ | _) h
  · exact hJ h
  · exact he h
  · exact he h
  · exact h

end ClawAugmentation

variable {V : Type} {G : SimpleGraph V} {q n : ℕ}
variable {D : RailDecomp G q (n + 1)} {a b : Fin (n + 1)} {hab : a < b}

namespace IsolatedRailClaw

open ClawAugmentation

variable (C : IsolatedRailClaw D hab) (i : Fin 3)

/-- An exterior vertex adjacent to every spine and leaf vertex. -/
def pageFan : SimpleGraph ((C.page i) ⊕ Unit) :=
  exteriorFan (G.induce (C.page i)) {x | x.val ∈ C.spine ∪ C.leaf i}

def pageCrossGraph : SimpleGraph (C.page i) where
  Adj x y := G.Adj x.val y.val ∧ ((x.val ∈ C.spine ∧ y.val ∉ C.spine) ∨
    (y.val ∈ C.spine ∧ x.val ∉ C.spine))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- Retain the spine-to-interior edges and the exterior vertex joined
to the spine alone. -/
def crossFan : SimpleGraph ((C.page i) ⊕ Unit) :=
  exteriorFan (C.pageCrossGraph i) {x | x.val ∈ C.spine}

theorem crossFan_le_pageFan : C.crossFan i ≤ C.pageFan i :=
  exteriorFan_mono _ _ (fun _ _ h => h.1) (fun _ h => Or.inl h)

theorem crossFan_two_colourable : (C.crossFan i).Colorable 2 := by
  classical
  let colour : (C.page i) ⊕ Unit → Fin 2 :=
    fun v => v.elim (fun x => if x.val ∈ C.spine then 0 else 1) (fun _ => 1)
  refine ⟨⟨colour, ?_⟩⟩
  rintro (x | _) (y | _) heq
  · change G.Adj x.val y.val ∧ ((x.val ∈ C.spine ∧ y.val ∉ C.spine) ∨
      (y.val ∈ C.spine ∧ x.val ∉ C.spine)) at heq
    rcases heq.2 with ⟨hx, hy⟩ | ⟨hy,hx⟩ <;> simp [colour, hx, hy]
  · change x.val ∈ C.spine at heq
    simp [colour, heq]
  · change y.val ∈ C.spine at heq
    simp [colour, heq]
  · exact heq.elim

theorem pageFan_order [Finite V] :
    order ((C.page i) ⊕ Unit) = C.spine.ncard + (C.page i \ C.spine).ncard + 1 := by
  rw [order, Nat.card_sum, Nat.card_coe_set_eq, Nat.card_unique]
  rw [← Set.ncard_sdiff_add_ncard_of_subset (C.spine_subset_page i)]
  omega

theorem pageFan_edge_count [Finite V] :
    edgeCount (C.pageFan i) = edgeCount (railSection G (C.page i)) + C.spine.ncard + (C.leaf i).ncard := by
  have disj : Disjoint C.spine (C.leaf i) := D.route_disjoint hab.le hab.le
    (fun h => Fin.succ_ne_zero i (C.label.injective h).symm)
  let ends : Set (C.page i) := {x | x.val ∈ C.spine ∪ C.leaf i}
  have hends : Subtype.val '' ends = (C.spine ∪ C.leaf i) := by
    ext x
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun h =>
      ⟨⟨x, h.elim (fun h => C.spine_subset_page i h) (fun h => C.leaf_subset_page i h)⟩, h, rfl⟩⟩
  have hcard := Set.ncard_image_of_injective ends Subtype.val_injective
  rw [hends, Set.ncard_union_eq disj] at hcard
  have base : Sym2.map (Subtype.val : C.page i → V) '' (G.induce (C.page i)).edgeSet =
      (railSection G (C.page i)).edgeSet := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      constructor
      · rintro ⟨p, hp, e⟩
        induction p using Sym2.inductionOn with
        | _ u v =>
          have h : Sym2.map (Subtype.val : C.page i → V) s(u,v) ∈
              (railSection G (C.page i)).edgeSet := ⟨u.property, v.property, hp⟩
          exact e ▸ h
      · rintro ⟨hx, hy, he⟩
        exact ⟨s(⟨x,hx⟩,⟨y,hy⟩), he, rfl⟩
  have baseCard := Set.ncard_image_of_injective (G.induce (C.page i)).edgeSet
    (Sym2.map.injective (show Function.Injective (Subtype.val : C.page i → V) from Subtype.val_injective))
  rw [base] at baseCard
  change edgeCount (exteriorFan (G.induce (C.page i)) ends) = _
  rw [exteriorFan_edge_count, ← hcard]
  change (G.induce (C.page i)).edgeSet.ncard + (C.spine.ncard + (C.leaf i).ncard) =
    (railSection G (C.page i)).edgeSet.ncard + C.spine.ncard + (C.leaf i).ncard
  omega

theorem crossFan_edge_count [Finite V] :
    edgeCount (C.crossFan i) = (C.crossEdges i).ncard + C.spine.ncard := by
  let ends : Set (C.page i) := {x | x.val ∈ C.spine}
  have hends : Subtype.val '' ends = C.spine := by
    ext x
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy,
      fun h => ⟨⟨x, C.spine_subset_page i h⟩, h, rfl⟩⟩
  have hcard := Set.ncard_image_of_injective ends Subtype.val_injective
  rw [hends] at hcard
  have hedges : Sym2.map (Subtype.val : C.page i → V) '' (C.pageCrossGraph i).edgeSet =
      C.crossEdges i := by
    ext e
    constructor
    · rintro ⟨p, hp, e⟩
      induction p using Sym2.inductionOn with
      | _ u v =>
        rcases hp with ⟨he, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
        · exact ⟨u.val, hu, v.val, ⟨v.property,hv⟩, he, e⟩
        · exact ⟨v.val, hv, u.val, ⟨u.property,hu⟩, he.symm, Sym2.eq_swap.trans e⟩
    · rintro ⟨u, hu, v, hv, he, rfl⟩
      exact ⟨s(⟨u,C.spine_subset_page i hu⟩,⟨v,hv.1⟩), ⟨he, Or.inl ⟨hu,hv.2⟩⟩, rfl⟩
  have hedgeCard := Set.ncard_image_of_injective (C.pageCrossGraph i).edgeSet
    (Sym2.map.injective (show Function.Injective (Subtype.val : C.page i → V) from Subtype.val_injective))
  rw [hedges] at hedgeCard
  change edgeCount (exteriorFan (C.pageCrossGraph i) ends) = _
  rw [exteriorFan_edge_count, ← hcard]
  exact congrArg (fun v => v + (C.spine.ncard)) hedgeCard.symm

theorem pageFan_order_ge_three [Finite V] : 3 ≤ order ((C.page i) ⊕ Unit) := by
  have hh : {C.hostBoundary.left 0, C.hostBoundary.right 0} ⊆ C.spine := by
    rintro _ (rfl | h)
    · exact C.hostBoundary.left_mem_rail 0
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact C.hostBoundary.right_mem_rail 0
  have hc := Set.ncard_le_ncard hh
  rw [Set.ncard_pair (C.hostBoundary.advances 0)] at hc
  rw [C.pageFan_order]
  omega

theorem crossFan_planar (hp : IsPlanar (C.pageFan i)) : IsPlanar (C.crossFan i) := by
  obtain ⟨E⟩ := hp
  have hle := C.crossFan_le_pageFan i
  exact ⟨{ E with
    isLine := fun x hx y hy h => E.isLine x hx y hy (hle h)
    inter := fun x hx y hy u hu v hv h₁ h₂ hn => E.inter x hx y hy u hu v hv (hle h₁) (hle h₂) hn
    avoid := fun x hx y hy h => E.avoid x hx y hy (hle h) }⟩

end IsolatedRailClaw

/-- The bipartite planar edge inequality from Euler's formula. The
lower order hypothesis allows disconnected graphs and isolated vertices. -/
def BipartiteEulerBound : Prop :=
  ∀ {W : Type} [Finite W] (J : SimpleGraph W), 3 ≤ order W → IsPlanar J → J.Colorable 2 →
    edgeCount J ≤ 2 * order W - 4

namespace IsolatedRailClaw

variable (C : IsolatedRailClaw D hab)

/-- An exterior fan on each page suffices for both geometric edge
inequalities, using the ordinary and bipartite forms of Euler's bound. -/
theorem no_long_claw_of_planar_fans [Finite V] (ext : ExternalInputs)
    (bipartiteEuler : BipartiteEulerBound)
    (hG : IsSevenConnected G) (hD : D.Homogeneous) (hlen : a.val + 7 ≤ b.val)
    (stable : C.hostBoundary.inducedLinkage.StableBridges)
    (fans : ∀ i, IsPlanar (C.pageFan i)) : False := by
  apply C.no_long_claw_of_page_bounds hG hD stable hlen
  · intro i
    have h := (ext.Euler _ (C.pageFan_order_ge_three i) (fans i)).1
    have hc := C.pageFan_order_ge_three i
    rw [C.pageFan_edge_count, C.pageFan_order] at h
    rw [C.pageFan_order] at hc
    omega
  · intro i
    have h := bipartiteEuler _ (C.pageFan_order_ge_three i)
      (C.crossFan_planar i (fans i)) (C.crossFan_two_colourable i)
    have hc := C.pageFan_order_ge_three i
    rw [C.crossFan_edge_count, C.pageFan_order] at h
    rw [C.pageFan_order] at hc
    omega

end IsolatedRailClaw

end Paper2
