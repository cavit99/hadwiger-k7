module

public import Paper2.HighTangle.ReceiverClearedDisc
public import GraphMinor.GM16.EmbeddedLineGraphDrawing
import GraphMinor.GM09.CircleCut
import GraphMinor.GM07.Defs
import GraphMinor.HP25.SplitTools

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph Graph GraphMinor GraphMinor.HP25 GraphMinor.Surface GraphMinor.GM09 Topology

variable {V : Type} {G H : SimpleGraph V} {R : Set V}

/-- Draw the literal portion of a host on exactly the retained labels.
Vertices outside the disc are absent, and its edge lines are unchanged. -/
theorem draw_receiver_disc_portion [Finite V] {S : Type} [TopologicalSpace S] [T2Space S]
    (d : PlaneEmbedding H R) (leHost : H ≤ G) (chart : ℂ → S) (embedding : IsEmbedding chart) :
    let K := (Graph.ofSimpleGraph H).induce R
    K ≤ Graph.ofSimpleGraph G ∧ ∃ Γ : GraphDrawing K S,
      Γ.drawing.U = chart '' d.U ∧
      (∀ v : K.vertexSet, (Γ.iso.vertexEquiv v).val = chart (d.pt v.val)) ∧
      ∀ u v, ∀ e : K.IsLink s(u, v) u v,
        closure (Γ.iso.edgeEquiv ⟨s(u, v), e.edge_mem⟩).val = chart '' d.line u v := by
  classical
  intro K
  let line : Sym2 V → Set ℂ := Sym2.lift ⟨d.line, d.line_comm⟩
  have info {e : Sym2 V} {u v : V} (h : K.IsLink e u v) : e = s(u, v) ∧ H.Adj u v := by
    obtain ⟨⟨same, edge⟩, _, _⟩ := h
    exact ⟨same, H.mem_edgeSet.1 (same ▸ edge)⟩
  have below : K ≤ Graph.ofSimpleGraph G := by
    refine ⟨fun _ _ => mem_univ _, ?_⟩
    intro e x y hh
    obtain ⟨same, edge⟩ := info hh
    exact ⟨same, same.symm ▸ G.mem_edgeSet.2 (leHost edge)⟩
  have noloop (e : Sym2 V) (u : V) : ¬ K.IsLoopAt e u := by
    intro h
    exact H.irrefl (info (show K.IsLink e u u from h)).2
  have arc (e : Sym2 V) (_ : e ∈ K.edgeSet) (u v : V) (h : K.IsLink e u v) :
      IsLineWithEnds (line e) (d.pt u) (d.pt v) := by
    have he := info h
    rw [he.1]
    exact d.isLine u h.2.1 v h.2.2 he.2
  have onEdge (e : Sym2 V) (he : e ∈ K.edgeSet) (w : V) (hw : w ∈ K.vertexSet)
      (hz : d.pt w ∈ line e) : K.Inc e w := by
    obtain ⟨u, v, h⟩ := K.exists_isLink_of_mem_edgeSet he
    have he := info h
    rw [he.1] at hz
    rcases d.avoid u h.2.1 v h.2.2 he.2 w hw hz with rfl | rfl
    · exact ⟨v, h⟩
    · exact ⟨u, h.symm⟩
  have meet (e : Sym2 V) (he : e ∈ K.edgeSet) (f : Sym2 V) (hf : f ∈ K.edgeSet)
      (hne : e ≠ f) : line e ∩ line f ⊆ d.pt '' K.vertexSet := by
    obtain ⟨u, v, h⟩ := K.exists_isLink_of_mem_edgeSet he
    obtain ⟨x, y, h'⟩ := K.exists_isLink_of_mem_edgeSet hf
    have e' := info h
    have f' := info h'
    intro z hz
    rw [e'.1, f'.1] at hz hne
    obtain ⟨w, ⟨hw, _⟩, hpt⟩ := d.inter u h.2.1 v h.2.2 x h'.2.1 y h'.2.2
      e'.2 f'.2 hne hz
    exact ⟨w, hw.elim (fun eq => eq.symm ▸ h.2.1) (fun eq => eq.symm ▸ h.2.2), hpt⟩
  obtain ⟨Γ, hpts, register, lines⟩ := GM16.exists_graphDrawing_of_embedded_lines
    K (Set.toFinite _) (Set.toFinite _) d.pt d.injOn line noloop arc onEdge meet chart embedding
  have anchored (u v : V) (e : K.IsLink s(u, v) u v) :
      closure (Γ.iso.edgeEquiv ⟨s(u, v), e.edge_mem⟩).val = chart '' d.line u v :=
    lines ⟨s(u, v), e.edge_mem⟩
  refine ⟨below, Γ, ?_, register, anchored⟩
  ext z
  constructor
  · intro hz
    have divides : z ∈ Γ.drawing.V ∨ ∃ E ∈ Γ.drawing.E, z ∈ E := by
      by_cases h : z ∈ Γ.drawing.V
      · exact Or.inl h
      · have legal : z ∈ Γ.drawing.U \ Γ.drawing.V := ⟨hz, h⟩
        exact Or.inr ⟨_, GM07.pathComponentIn_mem_arcComponentsIn legal, mem_pathComponentIn_self legal⟩
    rcases divides with h | ⟨E, hE, hz⟩
    · obtain ⟨x, hx, hpos⟩ := hpts ▸ h
      exact ⟨d.pt x, d.pt_mem_U hx, hpos⟩
    ·
      obtain ⟨e, ehe⟩ := Γ.iso.edgeEquiv.surjective ⟨E, hE⟩
      obtain ⟨u, v, hu⟩ := K.exists_isLink_of_mem_edgeSet e.2
      have parts := info hu
      have eq : Γ.iso.edgeEquiv ⟨s(u, v), (parts.1 ▸ hu.edge_mem)⟩ = ⟨E, hE⟩ :=
        (congrArg Γ.iso.edgeEquiv (Subtype.ext parts.1.symm)).trans ehe
      have hclosed := anchored u v (parts.1 ▸ hu)
      rw [eq] at hclosed
      obtain ⟨z', hz', hpos⟩ := hclosed ▸ (subset_closure hz : z ∈ closure E)
      exact ⟨z', d.line_subset_U hu.2.1 hu.2.2 parts.2 hz', hpos⟩
  · rintro ⟨p, h | h, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := h
      exact Γ.drawing.V_subset_U (hpts.symm ▸ mem_image_of_mem (chart ∘ d.pt) hv)
    · obtain ⟨u, hu, h⟩ := mem_iUnion₂.1 h
      obtain ⟨v, hv, h⟩ := mem_iUnion₂.1 h
      obtain ⟨e, hz⟩ := mem_iUnion.1 h
      have link : K.IsLink s(u, v) u v := ⟨⟨rfl, e⟩, hu, hv⟩
      let E := Γ.iso.edgeEquiv ⟨s(u, v), link.edge_mem⟩
      exact Γ.drawing.closure_subset_U E.2
        ((anchored u v link).symm ▸ mem_image_of_mem chart hz)

/-- The oriented plane boundary supplies the ordinary cyclic permutation
of the literal host labels on it. -/
theorem receiver_cyclic_order_in_plane [Finite V] {A : Set ℂ} (φ : Circle ≃ₜ A)
    (rim : Set V) (nonempty : rim.Nonempty) (ν : V → ℂ)
    (injective : InjOn ν rim) (points : ∀ x ∈ rim, ν x ∈ A) :
    ∃ Ω : CyclicPerm V, Ω.bar = rim ∧ AgreesWithOArcHomeo ν Ω A φ := by
  let j := complexPlane.toHomeomorph
  let φ' := φ.trans (j.isEmbedding.homeomorphImage A)
  obtain ⟨L, θ, nodup, nonnil, bar, angles, registered⟩ := exists_sorted_list φ' (Set.toFinite rim)
    nonempty (ν := j ∘ ν) (fun _ hu _ hv eq => injective hu hv (j.injective eq))
    (fun x hx => mem_image_of_mem j (points x hx))
  let Ω := CyclicPerm.ofNodupList L nodup nonnil
  have barEq : Ω.bar = rim := bar
  refine ⟨Ω, barEq, fun x hx => points x (barEq ▸ hx), ?_⟩
  intro x y z order
  obtain ⟨t₁, t₂, t₃, h₁, h₂, h₃, hx, hy, hz⟩ := exists_angles_of_isClockwise3
    (CyclicPerm.isOrbitList_ofNodupList L nodup nonnil) angles
    (T := fun v => {ν v}) (f := fun t => (φ (Circle.exp t)).val)
    (fun t => by simp only [circle_exp_add_two_pi]) (by
      intro v hv
      exact mem_singleton_iff.2 (j.injective (registered v (barEq ▸ hv)))) order
  exact ⟨t₁, t₂, t₃, h₁, h₂, h₃, mem_singleton_iff.1 hx, mem_singleton_iff.1 hy,
    mem_singleton_iff.1 hz⟩

end Paper2.HighTangle
