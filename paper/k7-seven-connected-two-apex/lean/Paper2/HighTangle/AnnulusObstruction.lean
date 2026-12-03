module

public import Paper2.HighTangle.Linkage
import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

private theorem bag_hits_interval {m : ℕ} (D : LinearDecomp G m)
    {S : Set V} (hS : (G.induce S).Connected) {i j k : Fin (m + 1)}
    (hij : i ≤ j) (hjk : j ≤ k) (hi : (D.bag i ∩ S).Nonempty)
    (hk : (D.bag k ∩ S).Nonempty) :
    (D.bag j ∩ S).Nonempty := by
  by_contra hn
  have avoid (v : S) : v.val ∉ D.bag j := fun h => hn ⟨v.val, h, v.2⟩
  let left (v : S) : Prop := ∃ a < j, v.val ∈ D.bag a
  have for_edge {u v : S} (e : (G.induce S).Adj u v) : left u → left v := by
    rintro ⟨a, ha, hu⟩
    obtain ⟨b, hub, hvb⟩ := D.edge_bag (show G.Adj u.val v.val from e)
    have hb : b < j := by
      by_contra! hbj
      exact avoid u (D.interval ha.le hbj ⟨hu, hub⟩)
    exact ⟨b, hb, hvb⟩
  have for_walk {u v : S} (p : (G.induce S).Walk u v) : left u → left v := by
    induction p with
    | nil => exact id
    | cons e _ ih => exact ih ∘ for_edge e
  obtain ⟨u, hui, huS⟩ := hi
  obtain ⟨v, hvk, hvS⟩ := hk
  have hil : i < j := lt_of_le_of_ne hij (fun h => avoid ⟨u, huS⟩ (h ▸ hui))
  obtain ⟨p⟩ := hS.preconnected ⟨u, huS⟩ ⟨v, hvS⟩
  obtain ⟨b, hb, hVb⟩ := for_walk p ⟨i, hil, hui⟩
  exact avoid ⟨v, hvS⟩ (D.interval hb.le hjk ⟨hVb, hvk⟩)

private theorem all_bag_hits {m : ℕ} (D : LinearDecomp G m) {ι : Type}
    (S : ι → Set V) (hS : ∀ i, (G.induce (S i)).Connected)
    (htouch : ∀ i j, (S i ∩ S j).Nonempty) :
    ∃ b, ∀ i, (D.bag b ∩ S i).Nonempty := by
  classical
  have pair_hit (i j : ι) : ∃ b, (D.bag b ∩ S i).Nonempty ∧ (D.bag b ∩ S j).Nonempty := by
    obtain ⟨x, hi, hj⟩ := htouch i j
    obtain ⟨b, hb⟩ := mem_iUnion.1 (D.covers ▸ mem_univ x)
    exact ⟨b, ⟨x, hb, hi⟩, ⟨x, hb, hj⟩⟩
  let right (i : ι) : Finset (Fin (m + 1)) :=
    Finset.univ.filter (fun b => (D.bag b ∩ S i).Nonempty)
  have hr (i : ι) : (right i).Nonempty := by
    obtain ⟨b, hb, _⟩ := pair_hit i i
    exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩⟩
  let last (i : ι) : Fin (m + 1) := (right i).max' (hr i)
  have hlast (i : ι) : (D.bag (last i) ∩ S i).Nonempty :=
    (Finset.mem_filter.1 (Finset.max'_mem (right i) (hr i))).2
  have hmax (i : ι) {b : Fin (m + 1)} (hb : (D.bag b ∩ S i).Nonempty) : b ≤ last i :=
    Finset.le_max' (right i) b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
  by_cases hι : Nonempty ι
  · let I := (Set.finite_univ (α := Fin (m + 1))).subset (subset_univ (range last))
    have hI : I.toFinset.Nonempty := by
      obtain ⟨i⟩ := hι
      exact ⟨last i, I.mem_toFinset.2 (mem_range_self i)⟩
    let b := I.toFinset.min' hI
    have hb : b ∈ range last := I.mem_toFinset.1 (Finset.min'_mem _ _)
    obtain ⟨i, hi⟩ := hb
    refine ⟨b, fun j => ?_⟩
    obtain ⟨a, ha, hj⟩ := pair_hit i j
    have hab : a ≤ b := hi ▸ hmax i ha
    have hbj : b ≤ last j := Finset.min'_le I.toFinset (last j)
      (I.mem_toFinset.2 (mem_range_self j))
    exact bag_hits_interval D (hS j) hab hbj hj (hlast j)
  · exact ⟨0, fun i => (hι ⟨i⟩).elim⟩

theorem exists_disjoint_member_of_small_set [Finite V] {m : ℕ} {S : Fin m → Set V}
    (hd : Pairwise fun i j => Disjoint (S i) (S j)) {Z : Set V}
    (hZ : Z.ncard < m) : ∃ i, Disjoint (S i) Z := by
  classical
  by_contra! h
  have hm (i : Fin m) : ∃ v, v ∈ S i ∧ v ∈ Z := by
    have h' := h i
    simp only [Set.disjoint_left, not_forall, Classical.not_not] at h'
    obtain ⟨v, hv, hz⟩ := h'
    exact ⟨v, hv, hz⟩
  choose v hv hZ' using hm
  let f (i : Fin m) : Z := ⟨v i, hZ' i⟩
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hn
    have hvEq : v i = v j := congrArg Subtype.val he
    exact Set.disjoint_left.1 (hd hn) (hv i) (hvEq ▸ hv j)
  have hcard : m ≤ Z.ncard := by simpa using Nat.card_le_card_of_injective f hinj
  exact hZ.not_ge hcard

private theorem union_connected {A B : Set V}
    (hA : (G.induce A).Connected) (hB : (G.induce B).Connected)
    (hAB : (A ∩ B).Nonempty) : (G.induce (A ∪ B)).Connected := by
  obtain ⟨x, hx, hy⟩ := hAB
  refine (connected_iff_exists_forall_reachable _).2 ⟨⟨x, Or.inl hx⟩, ?_⟩
  rintro ⟨v, hv | hv⟩
  · exact (hA.preconnected ⟨x, hx⟩ ⟨v, hv⟩).map (G.induceHomOfLE subset_union_left).toHom
  · have p := (hB.preconnected ⟨x, hy⟩ ⟨v, hv⟩).map
      (G.induceHomOfLE (subset_union_right : B ⊆ A ∪ B)).toHom
    exact p

/-- In the annulus proof each cycle meets every traversal. The unions give
the obstruction to the small bags furnished by the singular linkage bound. -/
theorem annular_grid_bag_lower_bound [Finite V] {m n : ℕ} (D : LinearDecomp G m)
    (C P : Fin n → Set V) (hC : ∀ i, (G.induce (C i)).Connected)
    (hP : ∀ i, (G.induce (P i)).Connected)
    (hCd : Pairwise fun i j => Disjoint (C i) (C j))
    (hPd : Pairwise fun i j => Disjoint (P i) (P j))
    (hCP : ∀ i j, (C i ∩ P j).Nonempty) :
    ∃ b, n ≤ (D.bag b).ncard := by
  let S (ij : Fin n × Fin n) := C ij.1 ∪ P ij.2
  obtain ⟨b, hb⟩ := all_bag_hits D S
    (fun ij => union_connected (hC ij.1) (hP ij.2) (hCP ij.1 ij.2))
    (fun i j => by
      obtain ⟨v, hv, hw⟩ := hCP i.1 j.2
      exact ⟨v, Or.inl hv, Or.inr hw⟩)
  refine ⟨b, ?_⟩
  by_contra! h
  obtain ⟨i, hi⟩ := exists_disjoint_member_of_small_set hCd h
  obtain ⟨j, hj⟩ := exists_disjoint_member_of_small_set hPd h
  obtain ⟨v, hv, hx | hx⟩ := hb (i, j)
  · exact Set.disjoint_left.1 hi hx hv
  · exact Set.disjoint_left.1 hj hx hv

/-- The edge set of a linkage, forgetting the order in which arms are listed. -/
def SourceLinkage.edges {X Y : Set V} (L : SourceLinkage G X Y) : Set (Sym2 V) :=
  ⋃ x : X, {e | e ∈ (L.walk x).edges}

/-- Diestel–Kawarabayashi–Wollan, Lemma 5.1. The endpoint sets are fixed
and uniqueness is among all linkages between them. -/
def DKW2012_5_1 : Prop :=
  ∀ {V : Type} [Finite V] {G : SimpleGraph V} {X Y : Set V} (P : SourceLinkage G X Y),
    Function.Bijective (fun x : X => (⟨P.finish x, P.finish_mem x⟩ : Y)) →
    (⋃ x : X, {v | v ∈ (P.walk x).support}) = univ →
    (∀ Q : SourceLinkage G X Y,
      Function.Bijective (fun x : X => (⟨Q.finish x, Q.finish_mem x⟩ : Y)) → Q.edges = P.edges) →
    ∃ (m : ℕ) (D : LinearDecomp G m), ∀ i, (D.bag i).ncard ≤ X.ncard + 1

private theorem ncard_list_support {α : Type} [Finite α] {L : List α} (hL : L.Nodup) :
    {x | x ∈ L}.ncard = L.length := by
  classical
  have h : {x | x ∈ L} = (L.toFinset : Set α) := by ext x; simp
  rw [h, Set.ncard_coe_finset, List.toFinset_card_of_nodup hL]

/-- Each path contributes one fewer edge than vertices, and the linkage's
vertex-disjointness makes both counts additive. -/
theorem SourceLinkage.ncard_edges_add [Finite V] {X Y : Set V} (P : SourceLinkage G X Y) :
    P.edges.ncard + X.ncard = (⋃ x : X, {v | v ∈ (P.walk x).support}).ncard := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have hdis : Pairwise fun x y : X =>
      Disjoint {e | e ∈ (P.walk x).edges} {e | e ∈ (P.walk y).edges} := by
    intro x y hxy
    refine Set.disjoint_left.2 ?_
    intro e he he'
    induction e using Sym2.inductionOn with
    | hf u v =>
      exact Set.disjoint_left.1 (P.disjoint hxy) ((P.walk x).fst_mem_support_of_mem_edges he)
        ((P.walk y).fst_mem_support_of_mem_edges he')
  rw [SourceLinkage.edges, ncard_iUnion_of_finite (fun _ => Set.toFinite _) hdis,
    ncard_iUnion_of_finite (fun _ => Set.toFinite _) P.disjoint]
  simp only [finsum_eq_sum_of_fintype, ncard_list_support (P.isPath _).isTrail.edges_nodup,
    ncard_list_support (P.isPath _).support_nodup, Walk.length_edges, Walk.length_support]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Set.fintypeCard_eq_ncard]
  rfl

/-- The singularity step in Lemma 2.2. In a graph spanned by an edge-minimal
linkage and a disjoint set of cycle edges, every linkage with the same
terminal sets has the same edge set. -/
theorem singular_of_spanning_minimum_edge_union [Finite V] {X Y : Set V}
    (P : SourceLinkage G X Y) (E : Set (Sym2 V))
    (hgraph : G.edgeSet = P.edges ∪ E) (hdis : Disjoint P.edges E)
    (hspan : (⋃ x : X, {v | v ∈ (P.walk x).support}) = univ)
    (hmin : ∀ Q : SourceLinkage G X Y,
      Function.Bijective (fun x : X => (⟨Q.finish x, Q.finish_mem x⟩ : Y)) →
      (P.edges ∪ E).ncard ≤ (Q.edges ∪ E).ncard) :
    ∀ Q : SourceLinkage G X Y,
      Function.Bijective (fun x : X => (⟨Q.finish x, Q.finish_mem x⟩ : Y)) → Q.edges = P.edges := by
  intro Q hbij
  have hsub : Q.edges ∪ E ⊆ P.edges ∪ E := by
    rintro e (hq | he)
    · rw [← hgraph]
      obtain ⟨x, hx⟩ := mem_iUnion.1 hq
      exact (Q.walk x).edges_subset_edgeSet hx
    · exact Or.inr he
  have heq := eq_of_subset_of_ncard_le hsub (hmin Q hbij)
  have hsub' : P.edges ⊆ Q.edges := by
    intro e he
    have h : e ∈ Q.edges ∪ E := (Set.ext_iff.1 heq e).2 (Or.inl he)
    exact h.resolve_right (fun hE => Set.disjoint_left.1 hdis he hE)
  have hp := P.ncard_edges_add
  have hq := Q.ncard_edges_add
  have hvs := ncard_le_ncard (subset_univ (⋃ x : X, {v | v ∈ (Q.walk x).support}))
  rw [hspan] at hp
  exact (eq_of_subset_of_ncard_le hsub' (by omega)).symm

/-- In the edge-minimal annulus, the original traversals and two extra
traversals cannot all meet the same `|X| + 2` nested cycles. -/
theorem no_extra_traversals_of_singular_linkage [Finite V] (dkw : DKW2012_5_1)
    {X Y : Set V} (P : SourceLinkage G X Y)
    (hbij : Function.Bijective (fun x : X => (⟨P.finish x, P.finish_mem x⟩ : Y)))
    (hspan : (⋃ x : X, {v | v ∈ (P.walk x).support}) = univ)
    (hsingular : ∀ Q : SourceLinkage G X Y,
      Function.Bijective (fun x : X => (⟨Q.finish x, Q.finish_mem x⟩ : Y)) → Q.edges = P.edges)
    (C R : Fin (X.ncard + 2) → Set V)
    (hC : ∀ i, (G.induce (C i)).Connected) (hR : ∀ i, (G.induce (R i)).Connected)
    (hc : Pairwise fun i j => Disjoint (C i) (C j)) (hr : Pairwise fun i j => Disjoint (R i) (R j))
    (hCR : ∀ i j, (C i ∩ R j).Nonempty) : False := by
  obtain ⟨_, D, hsmall⟩ := dkw P hbij hspan hsingular
  obtain ⟨i, hi⟩ := annular_grid_bag_lower_bound D C R hC hR hc hr hCR
  have h := hsmall i
  omega


end Paper2.HighTangle
