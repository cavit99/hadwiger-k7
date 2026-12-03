import BipartiteContractibility.Contraction
import BipartiteContractibility.MatroidUnion
import BipartiteContractibility.Normalisation
import BipartiteContractibility.Projection
import BipartiteContractibility.ShoreCard

/-! Theorem 1.1, by strong induction on the order of the host. -/

namespace BipartiteContractibility

open SimpleGraph Set
open scoped BigOperators

universe u

private def singletonModel {T V : Type u} {H : SimpleGraph T} {G : SimpleGraph V}
    (r : T ↪ V) (h : ∀ ⦃i j⦄, H.Adj i j → G.Adj (r i) (r j)) :
    RootedModel H G r where
  bag i := {r i}
  root_mem _ := rfl
  nonempty i := ⟨r i, rfl⟩
  connected i := by
    rintro x y (hx : x = r i) (hy : y = r i)
    subst x
    subst y
    exact ⟨Walk.nil, by simp⟩
  disjoint := by
    intro i j hij
    exact Set.disjoint_singleton.mpr (fun hr => hij (r.injective hr))
  adjacent := fun {_ _} hij => ⟨_, rfl, _, rfl, h hij⟩

private theorem choose_shore {T V : Type u} {H : SimpleGraph T} {G : SimpleGraph V}
    {r : T ↪ V} (c : EndpointColouring H G r) {s : T → Bool} (cross : Bipartition H s) :
    ∃ side : T → Bool, Bipartition H side ∧
      Nat.card (Labels c (fun t => !(side t))) ≤ Nat.card (Labels c side) := by
  by_cases h : Nat.card (Labels c (fun t => !(s t))) ≤ Nat.card (Labels c s)
  · exact ⟨s, cross, h⟩
  · refine ⟨(fun t => !(s t)), ?_, ?_⟩
    · intro i j hij heq
      exact cross hij (Bool.not_inj heq)
    · simpa only [Bool.not_not] using (le_of_not_ge h)

/-- Every (H)-scheme for a finite bipartite (H) has a rooted (H)-minor.
Isolated roots are carried by the normalisation and every contraction, so
they need no separate deletion step. -/
theorem bipartite_contractible {T : Type u} [Finite T] (H : SimpleGraph T)
    (hb : ∃ side, Bipartition H side) : Contractible.{u,u} H := by
  classical
  obtain ⟨side, hside⟩ := hb
  have solve : ∀ n : ℕ, ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {r : T ↪ V},
      Nat.card V = n → Scheme H G r → Nonempty (RootedModel H G r) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V inst G r hn s
      obtain ⟨K, instK, G', q, ⟨normal⟩, ⟨c⟩, hKV⟩ := s.normalise
      letI := instK
      obtain ⟨side', cross, hshore⟩ := choose_shore c hside
      let P := c.projection side' cross
      letI := Fintype.ofFinite (LeftShore side')
      let ground : Set (Labels c side') := Set.univ
      have hground : Nat.card ground = Nat.card (Labels c side') :=
        Nat.card_congr (Equiv.Set.univ _)
      obtain ⟨I, hI, hmax⟩ := exists_maximizing_packing P.graph ground
      have hbudget : (∑ a : LeftShore side', (P.graph a).rank ground) ≤ Nat.card ground := by
        rw [hground]
        exact P.rank_sum_le_left_labels.trans hshore
      have hempty : Nat.card ↥(ground \ ground) = 0 := by
        simp only [Set.diff_self, Nat.card_coe_set_eq, Set.ncard_empty]
      have hub := packing_upper_bound P.graph (X := ground) hI
      rw [hempty, zero_add] at hub
      by_cases hfull : (∑ a, Nat.card (I a)) = ∑ a, (P.graph a).rank ground
      · have hspans : ∀ a, (P.graph a).Spans (I a) ground := by
          have heq : ∑ a, Nat.card (I a) = Nat.card ↥(ground \ ground) +
              ∑ a, (P.graph a).rank ground := by
            simpa only [hempty, zero_add] using hfull
          simpa only [show ground = Set.univ from rfl, Set.inter_univ] using
            graphic_union_equality_spans P.graph hI heq
        let minor := P.minor ground I (fun a => (hI.1 a).1) hI.2 hspans
        let model := singletonModel (H := H) (G := P.quotient ground) (P.roots ground)
          (fun {_ _} hij => P.root_adj_of_all cross hij)
        exact ⟨normal.lift (minor.lift model)⟩
      · obtain ⟨X, _, heq⟩ := graphic_union_rank P.graph hI hmax
        have hnX : X.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
          intro hX
          subst X
          simp only [Set.diff_empty, LabelledGraph.rank_empty, Finset.sum_const_zero, add_zero]
            at heq
          omega)
        let F (a : LeftShore side') := I a ∩ X
        have hF : ∀ a, F a ⊆ X := fun _ => Set.inter_subset_right
        have hdisj : Pairwise (fun a b => Disjoint (F a) (F b)) :=
          fun _ _ hab => (hI.2 hab).mono Set.inter_subset_left Set.inter_subset_left
        have hspans : ∀ a, (P.graph a).Spans (F a) X :=
          graphic_union_equality_spans P.graph hI heq
        have hlt : Nat.card (P.Vertex X) < n :=
          (P.card_lt X hnX).trans_le (hKV.trans_eq hn)
        have induction := ih _ hlt rfl (P.endpoint X cross).scheme
        exact induction.map (fun m => normal.lift ((P.minor X F hF hdisj hspans).lift m))
  intro V inst G r s
  exact solve _ rfl s

theorem bipartite_propertyStar {T : Type u} [Finite T] (H : SimpleGraph T)
    (hb : ∃ side, Bipartition H side) : PropertyStar.{u,u} H :=
  (contractible_iff_propertyStar H).mp (bipartite_contractible H hb)

end BipartiteContractibility
