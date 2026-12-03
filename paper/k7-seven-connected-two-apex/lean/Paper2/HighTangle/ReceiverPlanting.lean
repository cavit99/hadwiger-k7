module

public import Paper2.HighTangle.ReceiverCollar
public import Paper2.HighTangle.SubdivisionMinor
import Paper2.HandoffLifting

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.Surface

/-- Plant a mixed receiver template whose marked receiver vertices may
have arbitrary degree. The subcubic collar lifts to literal paths,
disjoint from every receiver bag, and every inward contact is retained
at its prescribed collar leaf. -/
theorem plant_marked_receiver_and_literal_collar (dt : DT2014_27)
    {S C R : Type} [TopologicalSpace S] [T2Space S] (hS : IsClosedSurface S)
    [Finite C] [Finite R] [LinearOrder C] {H : SimpleGraph (C ⊕ R)}
    (template : SurfaceGraphDrawing S H)
    (degree : ∀ c : C, Paper2.degree (H.comap Sum.inl) c ≤ 3)
    (nonisolated : ∀ c : C, ∃ v, (H.comap Sum.inl).Adj c v)
    (L : Set C) (slot : L → R)
    (leaves : ∀ l : L, Paper2.degree (H.comap Sum.inl) l.val ≤ 1)
    (attach : ∀ l : L, H.Adj (.inl l.val) (.inr (slot l))) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V} (D : SurfaceGraphDrawing S G)
      {θ : ℕ} {t : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
      {dist : Set S → Set S → ℕ}, GM14.HasTangleMetric D.drawing θ t dist →
      d ≤ θ → let δ := fun x y => dist {(D.vertex x).val} {(D.vertex y).val}
      (∀ x, δ x x = 0) → (∀ x y, δ x y = δ y x) →
      (∀ x y z, δ x z ≤ δ x y + δ y z) →
      ∀ supply : Set V, Nat.card R ≤ supply.ncard → Separated δ (2 * d + 1) supply →
        ∃ (J : TemplateSubdivision (H.comap Sum.inl) G)
          (M : MinorModel (H.comap Sum.inr) G) (root : R ↪ V),
          (∀ r, root r ∈ supply ∧ root r ∈ M.bag r) ∧
          (∀ r, Disjoint J.support (M.bag r)) ∧
          ∀ l : L, ∃ x ∈ M.bag (slot l), G.Adj (J.vertex l.val) x := by
  classical
  obtain ⟨d, hd, plant⟩ := plant_from_dispersed_supplies dt hS template
  refine ⟨d, hd, ?_⟩
  intro V _ G D θ t dist ht hθ δ hdiag hsym htri supply hcard hdist
  let number : R ≃ Fin (Nat.card R) := Finite.equivFinOfCardEq rfl
  let marked : Fin (Nat.card R) ↪ C ⊕ R :=
    number.symm.toEmbedding.trans ⟨Sum.inr, Sum.inr_injective⟩
  obtain ⟨P, source, hsource⟩ := plant D ht hθ hdiag hsym htri marked
    (fun _ => supply) (fun _ => hcard) (fun _ => hdist)
  let M : MinorModel (H.comap Sum.inr) G := {
    bag := fun r => P.bag (Sum.inr r)
    connected := fun r => P.connected (Sum.inr r)
    disjoint := fun {_ _} ne => P.disjoint (fun eq => ne (Sum.inr.inj eq))
    contact := fun {_ _} e => P.contact e }
  let root : R ↪ V := number.toEmbedding.trans source
  obtain ⟨J, avoidVertex, avoidPath, port⟩ :=
    receiver_collar_subdivision P degree nonisolated L slot leaves attach
  refine ⟨J, M, root, ?_, ?_, port⟩
  · intro r
    have er : marked (number r) = Sum.inr r :=
      congrArg Sum.inr (number.symm_apply_apply r)
    have inBag : source (number r) ∈ P.bag (Sum.inr r) := er ▸ (hsource (number r)).1
    exact ⟨(hsource (number r)).2, inBag⟩
  · intro r
    refine disjoint_left.2 ?_
    rintro z (hz | hz) hbag
    · obtain ⟨c, rfl⟩ := hz
      exact avoidVertex c r hbag
    · obtain ⟨e, he⟩ := mem_iUnion.1 hz
      exact avoidPath e z he r hbag

/-- Realise a registered receiver subdivision in the planted marked
bags. Every template vertex keeps its selected root, every bag remains
disjoint from the literal collar, and a matched gateway is adjacent to
the branch set at its prescribed slot. -/
theorem realize_template_in_marked_receiver {U R V L : Type} [LinearOrder U]
    {H : SimpleGraph U} {K : SimpleGraph R} {G : SimpleGraph V}
    (T : TemplateSubdivision H K) (M : MinorModel K G) (root : R ↪ V)
    (supply collar : Set V)
    (marked : ∀ r, root r ∈ supply ∧ root r ∈ M.bag r)
    (apart : ∀ r, Disjoint collar (M.bag r))
    (gateway : L → V) (slot : L → R)
    (contact : ∀ l, ∃ x ∈ M.bag (slot l), G.Adj (gateway l) x) :
    ∃ N : MinorModel H G,
      (∀ u, root (T.vertex u) ∈ supply ∧ root (T.vertex u) ∈ N.bag u) ∧
      (∀ u, Disjoint collar (N.bag u)) ∧
      ∀ l u, T.vertex u = slot l → ∃ x ∈ N.bag u, G.Adj (gateway l) x := by
  let N := T.toRoutedModel.toMinorModel.comp M
  have retains (u : U) : M.bag (T.vertex u) ⊆ N.bag u := fun _ hx =>
    ⟨T.vertex u, T.vertex_mem_routedBag u, hx⟩
  refine ⟨N, ?_, ?_, ?_⟩
  · intro u
    exact ⟨(marked (T.vertex u)).1, retains u (marked (T.vertex u)).2⟩
  · intro u
    refine disjoint_left.2 ?_
    rintro z hcollar ⟨r, _, hz⟩
    exact disjoint_left.1 (apart r) hcollar hz
  · intro l u he
    obtain ⟨x, hx, edge⟩ := contact l
    exact ⟨x, retains u (he.symm ▸ hx), edge⟩

end Paper2.HighTangle
