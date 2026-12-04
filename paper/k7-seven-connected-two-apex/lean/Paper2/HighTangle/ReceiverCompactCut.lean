module

public import Paper2.HighTangle.ReceiverCutDrawing
public import Paper2.HighTangle.ReceiverCutTemplate
public import Paper2.HighTangle.ReceiverGatewayAssembly
import GraphMinor.GM09.Section4b

@[expose] public section

namespace Paper2.HighTangle

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09 GraphMinor.HP25 GraphMinor.Surface

/-- Enumerate a selected subset of a society boundary in its cyclic order. -/
theorem receiver_enumerate_cyclic_set {V : Type} (Ω : CyclicPerm V) {T : Set V}
    (sub : T ⊆ Ω.bar) :
    ∃ t : Fin T.ncard ↪ V, range t = T ∧
      ∀ i j k, i < j → j < k → Ω.IsClockwise3 (t i) (t j) (t k) := by
  by_cases nonempty : T.Nonempty
  swap
  · have empty : T = ∅ := not_nonempty_iff_eq_empty.1 nonempty
    have zero : T.ncard = 0 := by rw [empty, ncard_empty]
    let t : Fin T.ncard ↪ V := (finCongr zero).toEmbedding.trans
      ⟨Fin.elim0, fun i => i.elim0⟩
    refine ⟨t, subset_antisymm (by rintro _ ⟨i, rfl⟩; exact (finCongr zero i).elim0) ?_,
      fun i => (finCongr zero i).elim0⟩
    intro x hx
    exact (nonempty ⟨x, hx⟩).elim
  obtain ⟨v, hv⟩ := nonempty
  obtain ⟨L, len, cover, _, order⟩ := Ω.exists_isClockwiseSeq_of_subset_bar sub hv
  let idx : Fin T.ncard ≃ Fin L.length := finCongr len.symm
  let t : Fin T.ncard ↪ V := idx.toEmbedding.trans ⟨L.get, order.1.injective_get⟩
  refine ⟨t, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact cover ▸ (show t i ∈ {v | v ∈ L} from List.get_mem L (idx i))
    · intro hx
      have this : x ∈ ({v | v ∈ L} : Set V) := cover.symm ▸ hx
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show x ∈ L from this)
      exact ⟨idx.symm i, (congrArg L.get (idx.apply_symm_apply i)).trans hi⟩
  · intro i j k hi hj
    have h := (Ω.mem_interval_of_lt order (show (idx i).val < (idx j).val from hi)
      (show (idx j).val < (idx k).val from hj) (idx k).isLt).2
    exact h

/-- Enumerate the selected witness toes in their original cyclic order. -/
theorem receiver_enumerate_toes {V : Type} (Ω : CyclicPerm V) {T : Set V}
    (sub : T ⊆ Ω.bar) (lower : 3 ≤ T.ncard) :
    ∃ t : Fin ((T.ncard - 3) + 3) ↪ V, range t = T ∧
      ∀ i j k, i < j → j < k → Ω.IsClockwise3 (t i) (t j) (t k) := by
  obtain ⟨t, cover, order⟩ := receiver_enumerate_cyclic_set Ω sub
  let idx := finCongr (show T.ncard - 3 + 3 = T.ncard from Nat.sub_add_cancel lower)
  let f := idx.toEmbedding.trans t
  exact ⟨f, subset_antisymm
    (fun _ ⟨i, eq⟩ => cover ▸ (show _ ∈ range t from ⟨idx i, eq⟩))
    (fun _ h => by
      obtain ⟨i, rfl⟩ := cover.symm ▸ h
      exact ⟨idx.symm i, congrArg t (idx.apply_symm_apply i)⟩),
    fun i j k hi hj => order (idx i) (idx j) (idx k) hi hj⟩

/-- Read the actual combed receiver shore in the same drawing as the
cut, the true inward rail tails and the previously drawn truncation. -/
theorem receiver_draw_combed_shore {V S : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [Nonempty S] (surface : IsClosedSurface S) (sphere : IsSphere S)
    {G : SimpleGraph V} {p q : ℕ} {L T : Graph V (Sym2 V)}
    {Γ : GraphDrawing L S} {A : RailedAnnulus G p q} {guard : Set S}
    (access : ReceiverAnnulusAccess Γ A guard)
    (host : L ≤ Graph.ofSimpleGraph G) (rest : T ≤ Graph.ofSimpleGraph G)
    (cover : L.edgeSet ∪ T.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
    {H : Set S} (hole : IsClosedDisc H) (disjoint : Disjoint access.disc H)
    (clear : Γ.drawing.U ⊆ (interior H)ᶜ)
    (shared : ∀ v : L.vertexSet, v.val ∈ T.vertexSet → (Γ.iso.vertexEquiv v).val ∈ H)
    {B : G.Subgraph} {ports : Set V}
    (onRing : ports ⊆ (A.ring ⟨p / 2, by have := A.rings_ge; omega⟩).toSubgraph.verts)
    (active : ports ⊆ B.verts)
    (vertices : B.verts ⊆ (A.interiorPart.verts ∪ {v ∈ A.compass.verts |
      A.drawing.pt v ∈ Surface.inner (A.drawing.cycleImage
        (A.ring ⟨p / 2, by have := A.rings_ge; omega⟩).support.dropLast)}) ∪ ports)
    (incidence : ∀ ⦃u v⦄, B.Adj u v → u ∉ ports ∨ v ∉ ports) :
    ∃ (_ : receiverLabelSubgraph B ≤ L) (d : PlaneEmbedding B.spanningCoe B.verts) (e : S → ℂ) (inv : ℂ → S),
      Disjoint B.verts T.vertexSet ∧ Continuous e ∧ InjOn e (interior H)ᶜ ∧
      ContinuousOn inv (e '' (interior H)ᶜ) ∧ LeftInvOn inv e (interior H)ᶜ ∧
      IsClosedDisc (e '' access.disc) ∧
      interior (e '' access.disc) = e '' interior access.disc ∧
      d.U = e '' graphDrawingSubgraphU Γ (receiverLabelSubgraph B) ∧
      d.U ⊆ interior (e '' access.disc) ∪ d.pt '' ports ∧
      (∀ v : B.verts, ∃ hv : v.val ∈ L.vertexSet,
        d.pt v.val = e (Γ.iso.vertexEquiv ⟨v.val, hv⟩).val) ∧
      ∀ C ⊆ (interior H)ᶜ, IsClosedDisc C →
        IsClosedDisc (e '' C) ∧ discBd (e '' C) = e '' discBd C := by
  let Q := receiverLabelSubgraph (A.ring ⟨p / 2, by have := A.rings_ge; omega⟩).toSubgraph
  have pointOnRing (v : Q.vertexSet) :
      (Γ.iso.vertexEquiv ⟨v.val, access.centreLe.vertexSet_mono v.2⟩).val ∈ frontier access.disc :=
    access.centreTrace.symm ▸ graphDrawingVertexSet_subset_subgraphU_of_mem Γ v.2
      ⟨access.centreLe.vertexSet_mono v.2, rfl⟩
  have located (v : B.verts) : ∃ h : v.val ∈ L.vertexSet,
      (Γ.iso.vertexEquiv ⟨v.val, h⟩).val ∈ access.disc := by
    rcases vertices v.2 with h | h
    · obtain ⟨hv, point⟩ := access.sideSound _ h
      exact ⟨hv, interior_subset point⟩
    · exact ⟨access.centreLe.vertexSet_mono (onRing h),
        access.closedDisc.isClosed.frontier_subset (pointOnRing ⟨_, onRing h⟩)⟩
  have noRest : Disjoint B.verts T.vertexSet := by
    refine disjoint_left.2 fun v hb ht => ?_
    obtain ⟨hv, hA⟩ := located ⟨v, hb⟩
    exact disjoint_left.1 disjoint hA (shared ⟨v, hv⟩ ht)
  have below := receiver_cut_below_drawn_graph host rest cover B (fun v hv => (located ⟨v, hv⟩).choose) noRest
  have strict (v : B.verts) (hv : v.val ∉ ports) :
      (Γ.iso.vertexEquiv ⟨v.val, below.vertexSet_mono v.2⟩).val ∈ interior access.disc := by
    obtain ⟨_, h⟩ := access.sideSound _ ((vertices v.2).resolve_right hv)
    exact h
  have intersection : B.verts ∩ Q.vertexSet = ports := by
    refine subset_antisymm (fun v h => ?_) (fun _ h => ⟨active h, onRing h⟩)
    by_contra hv
    exact (pointOnRing ⟨v, h.2⟩).2 (strict ⟨v, h.1⟩ hv)
  obtain ⟨d, e, inv, cont, inj, contInv, invId, disc, inner, trace, confined, points, discs⟩ :=
    receiver_draw_cut_shore surface sphere Γ below access.centreLe access.closedDisc hole disjoint clear
      access.centreTrace intersection strict incidence
  exact ⟨below, d, e, inv, noRest, cont, inj, contInv, invId, disc, inner, trace, confined,
    fun v => ⟨below.vertexSet_mono v.2, points v⟩, discs⟩

end Paper2.HighTangle
