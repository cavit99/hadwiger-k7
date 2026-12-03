module

public import Paper2.HighTangle.ReceiverMatchingDrawing
public import Paper2.HighTangle.CycleSplice
public import Paper2.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

/-- Disjoint port links between the exterior and the planted receiver
supply the matching edges of their joined minor model. Assign the
links up to their last edges to the exterior bags, preserving every
receiver bag and its marked vertices. -/
theorem receiver_matched_minor_model {A B I V : Type} {L : SimpleGraph A}
    {R : SimpleGraph B} {G : SimpleGraph V} (left : MinorModel L G) (right : MinorModel R G)
    (l : I ↪ A) (r : I ↪ B) (separated : ∀ a b, Disjoint (left.bag a) (right.bag b))
    (start finish : I → V) (P : ∀ i, G.Walk (start i) (finish i))
    (paths : ∀ i, (P i).IsPath)
    (starts : ∀ i, start i ∈ left.bag (l i))
    (finishes : ∀ i, finish i ∈ right.bag (r i))
    (disjointLinks : Pairwise fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j)))
    (leftOnly : ∀ i a, l i ≠ a → Disjoint (walkVertices (P i)) (left.bag a))
    (rightOnly : ∀ i b x, x ∈ walkVertices (P i) → x ∈ right.bag b → x = finish i) :
    ∃ M : MinorModel (receiverMatchedSum L R l r) G,
      (∀ a, left.bag a ⊆ M.bag (.inl a)) ∧ (∀ b, M.bag (.inr b) = right.bag b) := by
  have nontrivial (i : I) : ¬ (P i).Nil := (P i).not_nil_of_ne fun he =>
    disjoint_left.1 (separated (l i) (r i)) (starts i) (he.symm ▸ finishes i)
  let Q (i : I) := (P i).dropLast
  have support (i : I) : (Q i).support ++ [finish i] = (P i).support :=
    Walk.support_dropLast_concat (nontrivial i)
  have prefixSubset (i : I) : walkVertices (Q i) ⊆ walkVertices (P i) := by
    intro x hx
    change x ∈ (P i).support
    rw [← support i]
    exact List.mem_append.2 (Or.inl hx)
  have beforeEnd (i : I) {x : V} (hx : x ∈ walkVertices (Q i)) : x ≠ finish i := by
    have h := List.disjoint_of_nodup_append ((support i).symm ▸ (paths i).support_nodup)
    exact fun he => h hx (List.mem_singleton.2 he)
  let bag (a : A) := left.bag a ∪ ⋃ i, ⋃ (_ : l i = a), walkVertices (Q i)
  have inBag {i a} (h : l i = a) : walkVertices (Q i) ⊆ bag a :=
    fun _ hx => Or.inr (mem_iUnion₂.2 ⟨i, h, hx⟩)
  have conn (a : A) : (G.induce (bag a)).Connected := by
    obtain ⟨⟨x, hx⟩⟩ := (left.connected a).nonempty
    apply G.induce_connected_of_patches x (Or.inl hx)
    intro y hy
    rcases hy with hy | hy
    · exact ⟨left.bag a, subset_union_left, hx, hy, (left.connected a).preconnected _ _⟩
    · obtain ⟨i, h, hiy⟩ := mem_iUnion₂.1 hy
      let C := left.bag a ∪ walkVertices (Q i)
      have connected : (G.induce C).Connected :=
        G.induce_union_connected (left.connected a).preconnected (Q i).connected_induce_support.preconnected
          ⟨start i, h ▸ starts i, (Q i).start_mem_support⟩
      exact ⟨C, union_subset subset_union_left (inBag h), Or.inl hx, Or.inr hiy,
        connected.preconnected _ _⟩
  have leftDisjoint : Pairwise fun a a' => Disjoint (bag a) (bag a') := by
    intro a a' h
    refine disjoint_left.2 ?_
    intro x hx hx'
    rcases hx with hx | hx <;> rcases hx' with hx' | hx'
    · exact disjoint_left.1 (left.disjoint h) hx hx'
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx'
      exact disjoint_left.1 (leftOnly i a (hi.trans_ne h.symm)) (prefixSubset i hxi) hx
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
      exact disjoint_left.1 (leftOnly i a' (hi.trans_ne h)) (prefixSubset i hxi) hx'
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
      have hij : i ≠ j := fun he => h (hi.symm.trans (he.symm ▸ hj))
      exact disjoint_left.1 (disjointLinks hij) (prefixSubset i hxi) (prefixSubset j hxj)
  have mixedDisjoint (a : A) (b : B) : Disjoint (bag a) (right.bag b) := by
    refine disjoint_left.2 ?_
    intro x hx hr
    rcases hx with hx | hx
    · exact disjoint_left.1 (separated a b) hx hr
    · obtain ⟨i, _, hxi⟩ := mem_iUnion₂.1 hx
      exact beforeEnd i hxi (rightOnly i b x (prefixSubset i hxi) hr)
  have matched {a b} (h : ∃ i, l i = a ∧ r i = b) :
      ∃ x ∈ bag a, ∃ y ∈ right.bag b, G.Adj x y := by
    obtain ⟨i, ha, hb⟩ := h
    exact ⟨(P i).penultimate, inBag ha (Q i).end_mem_support,
      finish i, hb ▸ finishes i, (P i).adj_penultimate (nontrivial i)⟩
  let M : MinorModel (receiverMatchedSum L R l r) G := {
    bag := Sum.elim bag right.bag
    connected := Sum.rec conn right.connected
    disjoint := by
      rintro (a | b) (a' | b') h
      · exact leftDisjoint (fun he => h (congrArg Sum.inl he))
      · exact mixedDisjoint a b'
      · exact (mixedDisjoint a' b).symm
      · exact right.disjoint (fun he => h (congrArg Sum.inr he))
    contact := by
      rintro (a | b) (a' | b') h
      · obtain ⟨x, hx, y, hy, edge⟩ := left.contact h
        exact ⟨x, Or.inl hx, y, Or.inl hy, edge⟩
      · exact matched h
      · obtain ⟨x, hx, y, hy, edge⟩ := matched h
        exact ⟨y, hy, x, hx, edge.symm⟩
      · exact right.contact h }
  exact ⟨M, fun _ => subset_union_left, fun _ => rfl⟩

end Paper2.HighTangle
