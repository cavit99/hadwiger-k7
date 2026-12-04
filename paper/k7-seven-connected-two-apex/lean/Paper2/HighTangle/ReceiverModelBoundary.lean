module

public import Paper2.HighTangle.ReceiverLabelling
public import Paper2.HighTangle.ReceiverMatchingDrawing
import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.GM09

/-- Cutting the exterior forest off the receiver leaves at most five
boundary vertices per component. In the closed neighbourhood of each
component those vertices are leaves. In the full graph each of them
has its second marked vertex as its only neighbour on the receiver side. -/
theorem receiver_matched_forest_components {A B I : Type} [Finite I]
    (L : SimpleGraph A) (R : SimpleGraph B) (l : I ↪ A) (r : I ↪ B)
    (forest : L.IsAcyclic)
    (size : ∀ C : L.ConnectedComponent, {i | L.connectedComponentMk (l i) = C}.ncard ≤ 5)
    (next : I → B) (nextOutside : ∀ i, next i ∉ range r)
    (rightNeighbour : ∀ i y, R.Adj (r i) y ↔ y = next i) :
    let K := receiverMatchedSum L R l r
    let S : Set (A ⊕ B) := range Sum.inr
    ∀ D : (delete K S).ConnectedComponent, let W := componentVertices D
      (K.induce (W ∪ boundary K W)).IsAcyclic ∧ (boundary K W).ncard ≤ 5 ∧
      ∀ p ∈ boundary K W, ∃ x ∈ W, ∃ y ∈ S, K.Adj p x ∧ K.Adj p y ∧
        ∀ w, K.Adj p w → w = x ∨ w = y := by
  classical
  intro K S D W
  let toLeft : ↥(Sᶜ) → A
    | ⟨.inl a, _⟩ => a
    | ⟨.inr b, no⟩ => False.elim (no ⟨b, rfl⟩)
  have leftVal (x : ↥(Sᶜ)) : Sum.inl (toLeft x) = x.val := by
    rcases x with ⟨a | b, h⟩
    · rfl
    · exact (h ⟨b, rfl⟩).elim
  have leftInj : Function.Injective toLeft := fun x y h =>
    Subtype.ext ((leftVal x).symm.trans ((congrArg Sum.inl h).trans (leftVal y)))
  have leftEdge {x y : ↥(Sᶜ)} (e : K.Adj x.val y.val) : L.Adj (toLeft x) (toLeft y) := by
    have h : K.Adj (Sum.inl (toLeft x)) (Sum.inl (toLeft y)) := by rw [leftVal, leftVal]; exact e
    exact h
  let toGraph : delete K S →g L := ⟨toLeft, fun e => leftEdge e⟩
  have wLeft : W ⊆ Sᶜ := by
    intro x hx
    change x ∈ Subtype.val '' D.supp at hx
    obtain ⟨p, _, hpx⟩ := hx
    exact hpx ▸ p.property
  have boundaryMatch {p : A ⊕ B} (hp : p ∈ boundary K W) :
      ∃ i, p = Sum.inr (r i) ∧ Sum.inl (l i) ∈ W := by
    obtain ⟨b, hb⟩ := componentVertices_boundary_subset D hp
    obtain ⟨z, hz, adj⟩ := hp.2
    let a := toLeft ⟨z, wLeft hz⟩
    have za : Sum.inl a = z := leftVal ⟨z, wLeft hz⟩
    have cross : K.Adj (Sum.inr b) (Sum.inl a) := by rw [hb, za]; exact adj
    obtain ⟨i, hi, hj⟩ := cross
    exact ⟨i, hb.symm.trans (congrArg Sum.inr hj.symm), hi.symm ▸ za.symm ▸ hz⟩
  have closeNeighbour {i : I} {z : A ⊕ B} (hz : z ∈ W ∪ boundary K W)
      (edge : K.Adj (Sum.inr (r i)) z) : z = Sum.inl (l i) := by
    rcases z with a | b
    · obtain ⟨j, hj, eq⟩ := edge
      exact congrArg Sum.inl ((r.injective eq) ▸ hj).symm
    · have notW : Sum.inr b ∉ W := fun h => wLeft h ⟨b, rfl⟩
      obtain ⟨j, eq, _⟩ := boundaryMatch (hz.resolve_left notW)
      have hb : b = next i := (rightNeighbour i b).1 edge
      exact (nextOutside i ⟨j, (Sum.inr.inj eq).symm.trans hb⟩).elim
  have acyclic : (K.induce (W ∪ boundary K W)).IsAcyclic := by
    let H := K.induce (W ∪ boundary K W)
    intro x C hc
    change H.Walk x x at C
    let X : Set ↥(W ∪ boundary K W) := {z | z.val ∈ Sᶜ}
    have stays (w : ↥(W ∪ boundary K W)) (hw : w ∈ C.support) : w ∈ X := by
      by_contra hn
      have hs : w.val ∈ S := by
        by_contra h
        exact hn h
      have b : w.val ∈ boundary K W := w.property.resolve_left (fun h => wLeft h hs)
      obtain ⟨i, eq, _⟩ := boundaryMatch b
      let P := C.rotate w hw
      have hp : P.IsCycle := hc.rotate hw
      have snd : P.snd.val = Sum.inl (l i) := closeNeighbour P.snd.property (by
        rw [← eq]
        exact P.adj_snd hp.not_nil)
      have pen : P.penultimate.val = Sum.inl (l i) := closeNeighbour P.penultimate.property (by
        rw [← eq]
        exact (P.adj_penultimate hp.not_nil).symm)
      exact hp.snd_ne_penultimate (Subtype.ext (snd.trans pen.symm))
    let P := C.induce X stays
    let incl := SimpleGraph.Embedding.induce (G := H) X
    have mapped : P.map incl.toHom = C := Walk.map_induce ..
    have mappedCycle : (P.map incl.toHom).IsCycle := mapped.symm ▸ hc
    have hP : P.IsCycle := (Walk.isCycle_map_iff_of_injective incl.injective).1 mappedCycle
    let toL : H.induce X →g L :=
      ⟨fun z => toLeft ⟨z.val.val, z.property⟩, fun e => leftEdge e⟩
    have inj : Function.Injective toL := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥(Sᶜ) → A ⊕ B) (leftInj h)))
    exact forest _ (hP.map inj)
  refine ⟨acyclic, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := D.nonempty_supp
    let C := L.connectedComponentMk (toGraph z)
    let ports : Set I := {i | L.connectedComponentMk (l i) = C}
    have small : ports.ncard ≤ 5 := size C
    have contained : boundary K W ⊆ (Sum.inr ∘ r) '' ports := by
      intro p hp
      obtain ⟨i, h, x, hx, hxe⟩ := boundaryMatch hp
      have eq : toGraph x = l i :=
        Sum.inl.inj ((leftVal x).trans hxe)
      have reach : (delete K S).Reachable x z := ConnectedComponent.exact (hx.trans hz.symm)
      refine ⟨i, ?_, h.symm⟩
      change L.connectedComponentMk (l i) = L.connectedComponentMk (toGraph z)
      rw [← eq]
      exact ConnectedComponent.sound (reach.map toGraph)
    have bound : (((Sum.inr : B → A ⊕ B) ∘ r) '' ports).ncard ≤ ports.ncard := ncard_image_le
    exact (ncard_le_ncard contained ((Set.toFinite ports).image _)).trans (bound.trans small)
  · intro p hp
    obtain ⟨i, rfl, hi⟩ := boundaryMatch hp
    refine ⟨Sum.inl (l i), hi, Sum.inr (next i), ⟨next i, rfl⟩,
      ⟨i, rfl, rfl⟩, (rightNeighbour i _).2 rfl, ?_⟩
    rintro (a | b) e
    · obtain ⟨j, hj, eq⟩ := e
      exact Or.inl (congrArg Sum.inl ((r.injective eq) ▸ hj).symm)
    · exact Or.inr (congrArg Sum.inr ((rightNeighbour i b).1 e))

/-- A reconstructed society can use the matched receiver graph directly.
Its obstruction supplies the six bags, and the five-port bound moves a
marked vertex into every bag before adding the apex. -/
theorem k7_minor_of_matched_receiver_society (kntw : KNTWlarge_11_1_11_2) :
    ∃ s : ℕ, 1 ≤ s ∧ ∀ {A B I V : Type} [Finite A] [Finite B] [Finite I]
      {G : SimpleGraph V} (a : V) (L : SimpleGraph A) (R : SimpleGraph B) (l : I ↪ A) (r : I ↪ B)
      (U : Society (A ⊕ B) (Sym2 (A ⊕ B))),
      U.G = Graph.ofSimpleGraph (receiverMatchedSum L R l r) →
      IsNestedSociety U s → HasSocietyObstruction U →
      ∀ (M : MinorModel (receiverMatchedSum L R l r) (delete G {a})),
        (∀ b, ∃ v ∈ M.bag (.inr b), G.Adj a v.val) → L.IsAcyclic →
        (∀ C : L.ConnectedComponent, {i | L.connectedComponentMk (l i) = C}.ncard ≤ 5) →
        ∀ next : I → B, (∀ i, next i ∉ range r) →
          (∀ i y, R.Adj (r i) y ↔ y = next i) → HasK7Minor G := by
  obtain ⟨s, hs, find⟩ := kntw
  refine ⟨s, hs, ?_⟩
  intro A B I V fA fB fI G a L R l r U graph nested obstruction M labels forest size next outside adjacent
  let K := receiverMatchedSum L R l r
  have minor : IsMinor (clique 6) (Graph.ofSimpleGraph K).toSimpleGraph := graph ▸ find U nested obstruction
  obtain ⟨P⟩ := minor
  let e := Graph.toSimpleGraphOfSimpleGraphIso K
  let N := P.comp (MinorModel.ofHom e.toHom e.injective)
  apply k7_minor_of_assembled_receiver N a M (range Sum.inr)
    (receiver_matched_forest_components L R l r forest size next outside adjacent)
  rintro _ ⟨b, rfl⟩
  exact labels b

end Paper2.HighTangle
