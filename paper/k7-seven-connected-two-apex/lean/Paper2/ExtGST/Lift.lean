module

public import Paper2.ExtGST.Drawing
public import Paper2.ExtGST.Linkage

@[expose] public section

namespace Paper2.ExtGST

open Set Graph GraphMinor.GM22 SimpleGraph HighTangle

/-- A subgraph of the permitted host with the original terminal effect
supplies the full pairing and support conclusion of middle-belt combing. -/
theorem combed_linkage_of_sameEffectOn {V : Type} {G : SimpleGraph V} {p q : ℕ}
    (A : RailedAnnulus G p q) (hp : 5 ≤ p) {X Y : Set V} (L : SourceLinkage G X Y)
    {B : G.Subgraph} {M : Graph V (Sym2 V)} (hM : M ≤ subgraphGraph B)
    (heff : HasSameEffectOn M (subgraphGraph L.carrier) (X ∪ range L.finish))
    (hB : B ≤ A.compass ⊔ L.carrier)
    (hbelt : A.image B ∩ A.middleFive hp ⊆ ⋃ i, A.image (A.rail i).toSubgraph) :
    ∃ R : SourceLinkage G X Y, R.finish = L.finish ∧
      R.carrier.verts \ A.compass.verts ⊆ L.carrier.verts \ A.compass.verts ∧
      R.carrier.edgeSet \ A.compass.edgeSet ⊆ L.carrier.edgeSet \ A.compass.edgeSet ∧
      A.image R.carrier ∩ A.middleFive hp ⊆ ⋃ i, A.image (A.rail i).toSubgraph := by
  obtain ⟨R, hfinish, hR⟩ := sourceLinkage_of_sameEffectOn L hM
    subset_union_left subset_union_right heff
  have hRC := hR.trans hB
  refine ⟨R, hfinish, ?_, ?_,
    (inter_subset_inter_left _ (image_mono A hR)).trans hbelt⟩
  · rintro x ⟨hx, hnot⟩
    exact ⟨(hRC.1 hx).resolve_left hnot, hnot⟩
  · rintro e ⟨he, hnot⟩
    have hmem := Subgraph.edgeSet_mono hRC he
    rw [Subgraph.edgeSet_sup] at hmem
    exact ⟨hmem.resolve_left hnot, hnot⟩

end Paper2.ExtGST
