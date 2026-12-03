module

public import Paper2.HighTangle.ReceiverRuralOutcomes
import GraphMinor.GM09.Restriction
import GraphMinor.Planar.Defs

@[expose] public section

namespace Paper2.HighTangle

open Set Function SimpleGraph GraphMinor GraphMinor.Surface GraphMinor.GM09 Graph

variable {V S : Type} [TopologicalSpace S] [T2Space S] [Nonempty S]

/-- The multigraph induced on a vertex subset has the same labels as
the corresponding simple induced graph, with edge ends coerced back
to the ambient vertex type. -/
private noncomputable def receiver_induce_label_iso (G : SimpleGraph V) (R : Set V) :
    Iso (Graph.ofSimpleGraph (G.induce R)) ((Graph.ofSimpleGraph G).induce R) := by
  classical
  let H := (Graph.ofSimpleGraph G).induce R
  let K := Graph.ofSimpleGraph (G.induce R)
  let vert : V(K) ≃ V(H) := ⟨Subtype.val, fun x => ⟨x, mem_univ _⟩, fun x => Subtype.ext rfl, fun _ => rfl⟩
  have labeled (e : K.edgeSet) : Sym2.map Subtype.val e.val ∈ H.edgeSet := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      change s(x.val, y.val) ∈ H.edgeSet
      have link : H.IsLink s(x.val, y.val) x.val y.val := ⟨⟨rfl, he⟩, x.2, y.2⟩
      exact link.edge_mem
  let edge (e : K.edgeSet) : H.edgeSet := ⟨Sym2.map Subtype.val e.val, labeled e⟩
  have inj : Injective (Sym2.map (Subtype.val : R → V)) := Sym2.map.injective Subtype.val_injective
  have bij : Bijective edge := by
    refine ⟨fun x y eq => Subtype.ext (inj (congrArg Subtype.val eq)), ?_⟩
    rintro ⟨e, he⟩
    obtain ⟨x, y, link⟩ := H.exists_isLink_of_mem_edgeSet he
    change (Graph.ofSimpleGraph G).IsLink e x y ∧ x ∈ R ∧ y ∈ R at link
    obtain ⟨⟨heq, hG⟩, hx, hy⟩ := link
    have hadj : (G.induce R).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      change s(x, y) ∈ G.edgeSet
      exact heq ▸ hG
    exact ⟨⟨s(⟨x, hx⟩, ⟨y, hy⟩), hadj⟩, Subtype.ext heq.symm⟩
  refine ⟨vert, Equiv.ofBijective edge bij, ?_⟩
  intro e x y
  change K.IsLink e.val x.val y.val ↔
    H.IsLink (Sym2.map Subtype.val e.val) x.val.val y.val.val
  change (Graph.ofSimpleGraph (G.induce R)).IsLink e.val x.val y.val ↔
    ((Graph.ofSimpleGraph G).IsLink (Sym2.map Subtype.val e.val) x.val.val y.val.val ∧
      x.val.val ∈ R ∧ y.val.val ∈ R)
  rw [Graph.ofSimpleGraph_isLink, Graph.ofSimpleGraph_isLink]
  constructor
  · rintro ⟨he, hG⟩
    have hxy : s(x.val, y.val) ∈ (G.induce R).edgeSet := he ▸ hG
    have himage : Sym2.map (Subtype.val : R → V) e.val ∈ G.edgeSet := by
      rw [he]
      exact hxy
    exact ⟨⟨congrArg (Sym2.map (Subtype.val : R → V)) he, himage⟩, x.val.2, y.val.2⟩
  · rintro ⟨⟨he, hG⟩, _, _⟩
    have he' : e.val = s(x.val, y.val) := inj he
    have hxy : s(x.val, y.val) ∈ (G.induce R).edgeSet := by
      change s(x.val.val, y.val.val) ∈ G.edgeSet
      exact he ▸ hG
    exact ⟨he', he'.symm ▸ hxy⟩

/-- The nearly-rural alternative makes the whole host apex. At a shared
vertex the deletion is made on both halves, and the rural drawing is
registered to the restricted ordinary cyclic order. -/
theorem receiver_apex_of_nearly_rural_exterior [Finite V] {G : SimpleGraph V}
    (hS : IsClosedSurface S) (sphere : IsSphere S)
    {K : Graph V (Sym2 V)} (E : Society V (Sym2 V)) (inside : GraphDrawing K S)
    (hK : K ≤ Graph.ofSimpleGraph G) (hE : E.G ≤ Graph.ofSimpleGraph G)
    (hcoverV : V(K) ∪ V(E.G) = univ)
    (hcoverE : K.edgeSet ∪ E.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
    (hdis : Disjoint K.edgeSet E.G.edgeSet) (rim : V(K) ∩ V(E.G) = E.Ω.bar)
    (A : Set S) {B : Set S} (hB : IsClosedDisc B)
    (hinside : inside.drawing.U ⊆ A) (hmeet : A ∩ B ⊆ discBd B)
    {ν : V → S} {φ : Circle ≃ₜ discBd B}
    (hν : ∀ v : V(K), (inside.iso.vertexEquiv v).val = ν v.val)
    (agree : AgreesWithOArcHomeo ν E.Ω (discBd B) φ)
    (near : IsNearlyRural E) : IsKApex 1 G := by
  classical
  obtain ⟨a, _, U, hU, hΩ, Ω₀, hΩ₀, _, rural⟩ := near
  let N : Neighborhood V (Sym2 V) := ⟨U.G, U.Ω, Ω₀, U.finite_V, U.finite_E, U.bar_subset, hΩ₀⟩
  let R : Set V := {a}ᶜ
  let J := (Graph.ofSimpleGraph G).induce R
  let K' := deleteVertices K {a}
  have hK' : K' ≤ K := Graph.induce_le sdiff_subset
  have below (P : Graph V (Sym2 V)) (hP : P ≤ Graph.ofSimpleGraph G) : deleteVertices P {a} ≤ J :=
    ⟨fun _ hx => hx.2, fun _ _ _ link => ⟨hP.isLink_mono link.1, link.2.1.2, link.2.2.2⟩⟩
  have belowK : K' ≤ J := below K hK
  have belowN : N.G ≤ J := by
    change U.G ≤ J
    rw [hU]
    exact below E.G hE
  have coverV : V(K') ∪ V(N.G) = V(J) := by
    change V(K') ∪ V(U.G) = R
    rw [hU]
    change (V(K) \ {a}) ∪ (V(E.G) \ {a}) = R
    rw [← union_sdiff_distrib, hcoverV]
    ext v
    simp [R]
  have coverE : K'.edgeSet ∪ N.G.edgeSet = J.edgeSet := by
    refine subset_antisymm (union_subset belowK.edgeSet_mono belowN.edgeSet_mono) ?_
    intro e he
    obtain ⟨x, y, link⟩ := J.exists_isLink_of_mem_edgeSet he
    have host : (Graph.ofSimpleGraph G).IsLink e x y := link.1
    have both : e ∈ K.edgeSet ∪ E.G.edgeSet := hcoverE.symm ▸ host.edge_mem
    rcases both with hk | he'
    · have hlink := (hK.isLink_iff hk).2 host
      have keep : K'.IsLink e x y :=
        ⟨hlink, ⟨hlink.left_mem, link.2.1⟩, ⟨hlink.right_mem, link.2.2⟩⟩
      exact Or.inl keep.edge_mem
    · have hlink := (hE.isLink_iff he').2 host
      have keep : (deleteVertices E.G {a}).IsLink e x y :=
        ⟨hlink, ⟨hlink.left_mem, link.2.1⟩, ⟨hlink.right_mem, link.2.2⟩⟩
      exact Or.inr (show e ∈ U.G.edgeSet from hU.symm ▸ keep.edge_mem)
  have dis : Disjoint K'.edgeSet N.G.edgeSet := by
    refine hdis.mono hK'.edgeSet_mono ?_
    change U.G.edgeSet ⊆ E.G.edgeSet
    rw [hU]
    exact (Graph.induce_le sdiff_subset).edgeSet_mono
  have shared : V(K') ∩ V(N.G) = N.Ω.bar := by
    change V(K') ∩ V(U.G) = U.Ω.bar
    rw [hU, hΩ.1, ← rim]
    change (V(K) \ {a}) ∩ (V(E.G) \ {a}) = (V(K) ∩ V(E.G)) ∩ R
    ext x
    change ((x ∈ V(K) ∧ x ∉ ({a} : Set V)) ∧ (x ∈ V(E.G) ∧ x ∉ ({a} : Set V))) ↔
      (x ∈ V(K) ∧ x ∈ V(E.G)) ∧ x ∉ ({a} : Set V)
    tauto
  obtain ⟨in', _, hsub, _, register, _, _, _⟩ := GM09.GraphDrawing.ofSubgraph inside hK'
  have register' (x : V(K')) : (in'.iso.vertexEquiv x).val = ν x.val :=
    (register x).trans (hν _)
  have agree' : AgreesWithOArcHomeo ν U.Ω (discBd B) φ := by
    constructor
    · intro x hx
      exact agree.1 x (hΩ.bar_subset hx)
    · intro x y z h
      exact agree.2 x y z (hΩ.isClockwise3_iff.1 h).2.2.2
  obtain ⟨_, joint, _, _, _⟩ := receiver_glue_rural_neighborhood in' (N := N) rural belowK belowN
    coverV coverE dis shared A hB (hsub.trans hinside) hmeet register' agree'
  refine ⟨{a}, by simp, ?_⟩
  exact receiver_planar_of_spherical_drawing hS sphere
    (GraphDrawing.ofIso (receiver_induce_label_iso G R) joint)

end Paper2.HighTangle
