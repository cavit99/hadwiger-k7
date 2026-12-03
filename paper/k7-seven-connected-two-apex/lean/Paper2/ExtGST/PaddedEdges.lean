module

public import Paper2.ExtGST.BeltInsulation

@[expose] public section

namespace Paper2.ExtGST

open Set SimpleGraph GraphMinor Surface HighTangle

variable {V : Type} {G : SimpleGraph V} {p q : ℕ}

theorem image_iSup {ι : Type} (A : RailedAnnulus G p q) (B : ι → G.Subgraph) :
    A.image (⨆ i, B i) = ⋃ i, A.image (B i) := by
  refine subset_antisymm ?_ (iUnion_subset fun i => image_mono A (le_iSup B i))
  intro x hx
  rw [image_eq_gr] at hx
  rcases hx with ⟨v, hv, rfl⟩ | ⟨_, ⟨u, v, he, ha, rfl⟩, hz⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (Subgraph.verts_iSup ▸ hv.1)
    exact mem_iUnion.2 ⟨i, Or.inl (mem_image_of_mem _ ⟨hi, hv.2⟩)⟩
  · obtain ⟨i, hi⟩ := Subgraph.iSup_adj.1 he
    refine mem_iUnion.2 ⟨i, ?_⟩
    rw [image_eq_gr]
    exact Or.inr ⟨_, ⟨u, v, hi, ha, rfl⟩, hz⟩

theorem image_sup (A : RailedAnnulus G p q) (B C : G.Subgraph) :
    A.image (B ⊔ C) = A.image B ∪ A.image C := by
  refine subset_antisymm ?_ (union_subset (image_mono A le_sup_left) (image_mono A le_sup_right))
  intro x hx
  rw [image_eq_gr] at hx
  rcases hx with ⟨v, hv, rfl⟩ | ⟨_, ⟨u, v, he, ha, rfl⟩, hz⟩
  · exact hv.1.elim (fun h => Or.inl (Or.inl (mem_image_of_mem _ ⟨h, hv.2⟩)))
      (fun h => Or.inr (Or.inl (mem_image_of_mem _ ⟨h, hv.2⟩)))
  · rw [image_eq_gr, image_eq_gr]
    exact he.elim (fun h => Or.inl (Or.inr ⟨_, ⟨u, v, h, ha, rfl⟩, hz⟩))
      (fun h => Or.inr (Or.inr ⟨_, ⟨u, v, h, ha, rfl⟩, hz⟩))

/-- The points to be removed from the pictured part of the host. -/
def forbiddenBelt (A : RailedAnnulus G p q) (hp : 5 ≤ p) : Set ℂ :=
  A.middleFive hp \ ⋃ r, A.image (A.rail r).toSubgraph

theorem persistentCompass_avoids_forbiddenBelt (A : RailedAnnulus G p q) (hp : 5 ≤ p) :
    Disjoint (A.image (persistentCompass A)) (forbiddenBelt A hp) := by
  rw [persistentCompass, image_sup, image_iSup, image_iSup]
  refine disjoint_left.2 fun x hx hy => ?_
  rcases hx with hx | hx
  · obtain ⟨⟨i, hi⟩, hr⟩ := mem_iUnion.1 hx
    rw [ring_image_eq_cycleImage] at hr
    rcases hi with hl | hl
    · exact (A.nested i ⟨p / 2 - 2, by omega⟩ hl hy.1.1).1 hr
    · exact hy.1.2 (A.nested ⟨p / 2 + 2, by omega⟩ i hl (Or.inr hr))
  · exact hy.2 hx

private theorem edge_open_disjoint_ring {A : RailedAnnulus G p q} {u v : V}
    (he : A.compass.Adj u v) (i : Fin p) (hNot : ¬ (A.ring i).toSubgraph.Adj u v) :
    Disjoint (A.drawing.line u v \ {A.drawing.pt u, A.drawing.pt v})
      (A.drawing.cycleImage (A.ring i).support.dropLast) := by
  rw [← ring_image_eq_cycleImage, image_eq_gr]
  have hu := A.compass.edge_vert he
  have hv := A.compass.edge_vert he.symm
  refine disjoint_left.2 fun z hz hR => ?_
  rcases hR with ⟨w, hw, rfl⟩ | ⟨_, ⟨a, b, hR, hab, rfl⟩, hzab⟩
  · rcases A.drawing.avoid u hu v hv he w hw.2 hz.1 with rfl | rfl
    · exact hz.2 (Or.inl rfl)
    · exact hz.2 (Or.inr rfl)
  · have hne : s(u, v) ≠ s(a, b) := by
      intro eq
      rcases Sym2.eq_iff.1 eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hNot hR
      · exact hNot hR.symm
    obtain ⟨w, hw, rfl⟩ := A.drawing.inter u hu v hv a (A.compass.edge_vert hab)
      b (A.compass.edge_vert hab.symm) he hab hne ⟨hz.1, hzab⟩
    rcases hw.1 with rfl | hw
    · exact hz.2 (Or.inl rfl)
    · obtain rfl := mem_singleton_iff.1 hw
      exact hz.2 (Or.inr rfl)

theorem middleFive_subset_paddedBelt (A : RailedAnnulus G p q) (hp : 9 ≤ p) :
    A.middleFive (by omega) ⊆ paddedBelt A hp := by
  intro x hx
  refine ⟨Or.inl (A.nested ⟨p / 2 - 3, by omega⟩ ⟨p / 2 - 2, by omega⟩ ?_ hx.1),
    fun hi => hx.2 (A.nested ⟨p / 2 + 2, by omega⟩ ⟨p / 2 + 3, by omega⟩ ?_ (Or.inl hi))⟩
  · change p / 2 - 3 < p / 2 - 2
    omega
  · change p / 2 + 2 < p / 2 + 3
    omega

/-- Any compass edge whose closed arc meets the middle belt is contained
in the padded belt. -/
theorem line_subset_paddedBelt (A : RailedAnnulus G p q) (hp : 9 ≤ p)
    {u v : V} (he : A.compass.Adj u v)
    (hHit : (A.drawing.line u v ∩ A.middleFive (by omega)).Nonempty) :
    A.drawing.line u v ⊆ paddedBelt A hp := by
  let i : Fin p := ⟨p / 2 - 3, by omega⟩
  let j : Fin p := ⟨p / 2 + 3, by omega⟩
  let F := A.drawing.cycleImage (A.ring i).support.dropLast
  let I := A.drawing.cycleImage (A.ring j).support.dropLast
  let T := A.drawing.line u v
  let U := T \ {A.drawing.pt u, A.drawing.pt v}
  obtain ⟨f⟩ := ring_image_jordan A i
  obtain ⟨g⟩ := ring_image_jordan A j
  have HF := isJordanParts f
  have HI := isJordanParts g
  obtain ⟨x, hxT, hxM⟩ := hHit
  have hxF : x ∈ Surface.inner F :=
    A.nested i ⟨p / 2 - 2, by omega⟩ (by change p / 2 - 3 < p / 2 - 2; omega) hxM.1
  have hxI : x ∈ outer I := by
    have hOff : x ∉ closedInner I :=
      fun h => hxM.2 (A.nested ⟨p / 2 + 2, by omega⟩ j (by change p / 2 + 2 < p / 2 + 3; omega) h)
    have hs : x ∈ Surface.inner I ∪ outer I := HI.union_eq.symm ▸
      (show x ∈ Iᶜ from fun h => hOff (Or.inr h))
    exact hs.resolve_left fun h => hOff (Or.inl h)
  have hOn (k : Fin p) (hk : (A.ring k).toSubgraph.Adj u v) :
      x ∈ A.drawing.cycleImage (A.ring k).support.dropLast := by
    rw [← ring_image_eq_cycleImage, image_eq_gr]
    exact Or.inr ⟨_, ⟨u, v, hk, he, rfl⟩, hxT⟩
  have Hline : IsLineWithEnds T (A.drawing.pt u) (A.drawing.pt v) :=
    A.drawing.isLine u (A.compass.edge_vert he) v (A.compass.edge_vert he.symm) he
  have hCl : T ⊆ closure U := IsLineWithEnds.subset_closure_openArc Hline
  have hConn : IsPreconnected U := IsLineWithEnds.preconnected_openArc Hline
  have hUf : U ⊆ Surface.inner F := HF.subset_inner hConn
    (edge_open_disjoint_ring he i fun hk => hxF.1 (hOn i hk))
    (by rw [inter_comm]; exact mem_closure_iff.1 (hCl hxT) _ HF.isOpen_inner hxF)
  have hUi : U ⊆ outer I := HI.subset_outer hConn
    (edge_open_disjoint_ring he j fun hk => hxI.1 (hOn j hk))
    (by rw [inter_comm]; exact mem_closure_iff.1 (hCl hxT) _ HI.isOpen_outer hxI)
  change T ⊆ closedInner F \ Surface.inner I
  refine hCl.trans (closure_minimal (fun y hy => ⟨Or.inl (hUf hy), fun h =>
    disjoint_left.1 HI.disjoint h (hUi hy)⟩) ?_)
  exact HF.isCompact_closure_inner.isClosed.sdiff HI.isOpen_inner

end Paper2.ExtGST
