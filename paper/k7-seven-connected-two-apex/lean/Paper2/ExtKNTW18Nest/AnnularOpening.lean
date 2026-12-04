module

public import GraphMinor.Surface.TopologyStatements
public import GraphMinor.Surface.DiscGrow
public import GraphMinor.GM11.Defs
import GraphMinor.GM08.Section15CylinderCut
import GraphMinor.GM08.Section15PuncturedCylinder
import GraphMinor.GM08.Section15PuncturedDrawing
import GraphMinor.GM08.Section15ArcPullback
import GraphMinor.GM08.Section15PullbackEdges
import GraphMinor.GM08.Section6
import GraphMinor.GM12.Section3SubspaceArcs

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Topology Graph GraphMinor GraphMinor.Surface

private theorem closed_projection_homeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space X] {f : Y → X} (hf : Continuous f)
    {A : Set X} (hr : A ⊆ range f) (hi : InjOn f (f ⁻¹' A)) :
    ∃ e : (f ⁻¹' A : Set Y) ≃ₜ A, ∀ a, (e a).1 = f a.1 := by
  let g := A.restrictPreimage f
  have hg : Function.Bijective g := by
    refine ⟨fun a b h => Subtype.ext (hi a.2 b.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨a, ha⟩
    obtain ⟨b, rfl⟩ := hr ha
    exact ⟨⟨b, ha⟩, rfl⟩
  have hq : IsQuotientMap g := (hf.isClosedMap.restrictPreimage A).isQuotientMap
    hf.restrictPreimage hg.2
  let e := Equiv.ofBijective g hg
  refine ⟨⟨e, hq.continuous, ?_⟩, fun _ => rfl⟩
  rw [hq.continuous_iff]
  have hcomp : e.invFun ∘ g = id := funext fun a => e.symm_apply_apply a
  rw [hcomp]
  exact continuous_id

/-- Opening a slit between two disjoint caps gives a disc drawing.
Each old edge has its original incidence after projection, and the
only possible duplicated vertex of the drawing lies at the old end. -/
theorem open_annular_shell_drawing {T : Type} [TopologicalSpace T] [T2Space T]
    (hS : IsClosedSurface T) (hs : IsSphere T) (M : Drawing T)
    {D K L : Set T} (hD : IsClosedDisc D) (hK : IsClosedDisc K) (hDK : Disjoint D K)
    (hDoff : Disjoint (discInt D) M.U) (hKoff : Disjoint (discInt K) M.U)
    (hnD : M.IsNormal (discBd D)) (hnK : M.IsNormal (discBd K))
    {x y : T} (hL : IsLineWithEnds L x y) (hx : x ∈ discBd D) (hy : y ∈ discBd K)
    (hLD : L ∩ D = {x}) (hLK : L ∩ K = {y}) (hLM : L ∩ M.U ⊆ M.V ∩ {x}) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (f : Y → T) (H : Drawing Y),
      IsSurface Y ∧ IsClosedDisc (univ : Set Y) ∧ Continuous f ∧ H.IsProper ∧
      H.V = f ⁻¹' M.V ∧ bd Y = f ⁻¹' (discBd D ∪ discBd K ∪ L) ∧
      (∀ v ∈ M.V, ∃ w ∈ H.V, f w = v) ∧
      (∀ a b : Y, a ≠ b → a ∈ H.V → f a = f b → f a = x) ∧
      (∀ z ∈ L, (f ⁻¹' {z}).ncard = 2) ∧
      (∃ eb : E(M.toGraph) ≃ E(H.toGraph),
        ∀ e : E(M.toGraph), ∀ a b, H.toGraph.IsLink (eb e).1 a b →
          M.toGraph.IsLink e.1 (f a) (f b)) ∧
      (∃ A B : Set Y, A ∪ B = f ⁻¹' L ∧ Disjoint A B ∧ IsLine A ∧ IsLine B ∧
        BijOn f A L ∧ BijOn f B L) ∧
      (∀ J z, (J = D ∧ z = x ∨ J = K ∧ z = y) →
        ∃ e : (f ⁻¹' (discBd J \ {z}) : Set Y) ≃ₜ (discBd J \ {z} : Set T),
          ∀ a, (e a).1 = f a.1) ∧
      componentsIn (bd Y \ f ⁻¹' L) =
        {f ⁻¹' (discBd D \ {x}), f ⁻¹' (discBd K \ {y})} := by
  classical
  have : ConnectedSpace T := (GM11.IsSphere.isClosedSurface hs).2
  let P : Fin 2 → Set T := ![D, K]
  let Q := GM12.discComplement P
  let j : Q → T := Subtype.val
  obtain ⟨hQ, hcuffs, hneq, hQbd⟩ := GM08.cylinder_complement_two_discs hS hs hD hK hDK
  obtain ⟨G, hGU, hGV, hGp, _, g, hg⟩ :=
    GM08.exists_drawing_in_two_disc_complement hS M hD hK hDK hDoff hKoff hnD hnK
  have hdisj : Pairwise (fun a b => Disjoint (P a) (P b)) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact hDK
    · exact hDK.symm
    · exact (hab rfl).elim
  have hD_Q : discBd D ⊆ Q := GM12.disc_boundary_subset_discComplement hS P (by
    intro k
    fin_cases k
    · exact hD
    · exact hK) hdisj 0
  have hK_Q : discBd K ⊆ Q := GM12.disc_boundary_subset_discComplement hS P (by
    intro k
    fin_cases k
    · exact hD
    · exact hK) hdisj 1
  have hxb := hD_Q hx
  have hyb := hK_Q hy
  let u : Q := ⟨x, hxb⟩
  let v : Q := ⟨y, hyb⟩
  let F := j ⁻¹' L
  have hLQ : L ⊆ Q := by
    intro z hz
    by_cases hzD : z ∈ D
    · exact (mem_singleton_iff.mp (hLD ▸ ⟨hz, hzD⟩) : z = x).symm ▸ hxb
    by_cases hzK : z ∈ K
    · exact (mem_singleton_iff.mp (hLK ▸ ⟨hz, hzK⟩) : z = y).symm ▸ hyb
    exact subset_closure (by simpa [P, Fin.exists_fin_two] using And.intro hzD hzK)
  have hF : IsLineWithEnds F u v := GM12.isLineWithEnds_subtype_preimage hLQ hL
  have hFbd : F ∩ bd Q = {u, v} := by
    rw [hQbd]
    ext z
    constructor
    · rintro ⟨hz, hzD | hzK⟩
      · exact Or.inl (Subtype.ext (mem_singleton_iff.mp (hLD ▸ ⟨hz, discBd_subset D hzD⟩)))
      · exact Or.inr (Subtype.ext (mem_singleton_iff.mp (hLK ▸ ⟨hz, discBd_subset K hzK⟩)))
    · rintro (rfl | rfl)
      · exact ⟨hL.left_mem, Or.inl hx⟩
      · exact ⟨hL.right_mem, Or.inr hy⟩
  have hFnormal : G.IsNormal F := by
    rintro z ⟨hz, hzG⟩
    rw [hGV]
    change j z ∈ M.V
    exact (hLM ⟨hz, mem_preimage.mp (hGU ▸ hzG)⟩).1
  have huv : u ≠ v := by
    intro h
    have hxy : x = y := congrArg Subtype.val h
    exact Set.disjoint_left.mp hDK (discBd_subset D hx) (hxy.symm ▸ discBd_subset K hy)
  have hc : j ⁻¹' discBd D ∈ cuffs Q := hcuffs.symm ▸ Or.inl rfl
  have hd : j ⁻¹' discBd K ∈ cuffs Q := hcuffs.symm ▸ Or.inr rfl
  obtain ⟨Y, tY, ψ, hY, hdisc, hψ, A, B, hABd, hAB, hAL, hBL, hAψ, hBψ⟩ :=
    GM08.exists_disc_cut_of_cylinder_arc hQ hc hd hneq hx hy hF hFbd
  let := tY
  have hcut := GM07.IsCutAlongSet.of_isCutting hY hQ.1 hF.isCompact.isClosed hψ
  obtain ⟨H, hH, hHp, hHE⟩ := GM08.exists_pullback_drawing_of_normal_arc
    hQ.1 huv hF hFbd.subset hcut G hGp hFnormal
  let f := j ∘ ψ
  have : CompactSpace Y := hY.1
  have hf : Continuous f := continuous_subtype_val.comp hψ.1
  have hHV : H.V = f ⁻¹' M.V := hH.2.trans (congrArg (preimage ψ) hGV)
  have hbd : bd Y = f ⁻¹' (discBd D ∪ discBd K ∪ L) := by
    rw [← hcut.preimage_bd, hQbd, ← preimage_union]
    rfl
  have hfInj : InjOn f (f ⁻¹' Lᶜ) := fun a ha b hb hab => hψ.2.2.1 ha hb (Subtype.ext hab)
  have hfRange : Q ⊆ range f := by
    intro z hz
    obtain ⟨b, hb⟩ := hψ.2.1 ⟨z, hz⟩
    exact ⟨b, congrArg Subtype.val hb⟩
  have hbankD : L ∩ discBd D = {x} := by
    refine subset_antisymm ((inter_subset_inter_right L (discBd_subset D)).trans hLD.subset) ?_
    exact singleton_subset_iff.mpr ⟨hL.left_mem, hx⟩
  have hbankK : L ∩ discBd K = {y} := by
    refine subset_antisymm ((inter_subset_inter_right L (discBd_subset K)).trans hLK.subset) ?_
    exact singleton_subset_iff.mpr ⟨hL.right_mem, hy⟩
  have hbD : discBd D \ {x} = discBd D \ L := by
    rw [← hbankD]
    ext z
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hbK : discBd K \ {y} = discBd K \ L := by
    rw [← hbankK]
    ext z
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hsD : discBd D \ {x} ⊆ Lᶜ := hbD.symm ▸ sdiff_subset_compl (discBd D) L
  have hsK : discBd K \ {y} ⊆ Lᶜ := hbK.symm ▸ sdiff_subset_compl (discBd K) L
  have heD := closed_projection_homeomorph hf (sdiff_subset.trans (hD_Q.trans hfRange))
    (hfInj.mono (preimage_mono hsD))
  have heK := closed_projection_homeomorph hf (sdiff_subset.trans (hK_Q.trans hfRange))
    (hfInj.mono (preimage_mono hsK))
  refine ⟨Y, tY, f, H, hY, hdisc, hf, hHp, hHV, hbd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hGsur : ∃ w : Q, j w = z := by
      let z' := g.vertexEquiv.symm ⟨z, hz⟩
      refine ⟨z'.1, ?_⟩
      exact (hg z').symm.trans (congrArg Subtype.val (g.vertexEquiv.apply_symm_apply ⟨z, hz⟩))
    obtain ⟨w, hw⟩ := hGsur
    obtain ⟨a, rfl⟩ := hψ.2.1 w
    refine ⟨a, ?_, hw⟩
    rw [hHV]
    change j (ψ a) ∈ M.V
    exact hw.symm ▸ hz
  · intro a b hab ha heq
    have heq' : ψ a = ψ b := Subtype.ext heq
    have haF : ψ a ∈ F := by
      by_contra ht
      have hb : ψ b ∉ F := heq' ▸ ht
      exact hab (hψ.2.2.1 ht hb heq')
    have haf : a ∈ f ⁻¹' M.V := hHV ▸ ha
    exact (hLM ⟨haF, M.V_subset_U (mem_preimage.mp haf)⟩).2
  · intro z hz
    let w : Q := ⟨z, hLQ hz⟩
    have heq : f ⁻¹' {z} = ψ ⁻¹' {w} := by
      ext a
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [heq]
    exact hψ.2.2.2.1 w hz
  · have hEE := GM08.pullback_drawing_edges_eq hψ.2.1 hH hHE
    have hbij : BijOn (preimage ψ) G.E H.E := by
      rw [hEE]
      exact hψ.2.1.preimage_injective.injOn.bijOn_image
    let eb : E(M.toGraph) ≃ E(H.toGraph) := g.edgeEquiv.symm.trans (hbij.equiv (preimage ψ))
    refine ⟨eb, ?_⟩
    intro e a b hl
    have : T2Space Q := hQ.t2Space
    let e' := g.edgeEquiv.symm e
    have hi := GM08.isLink_image_of_pullback_edge hψ.1 hψ.1.isClosedMap hψ.2.1 hH e'.2 hl
    let a' : G.V := ⟨ψ a, hi.left_mem⟩
    let b' : G.V := ⟨ψ b, hi.right_mem⟩
    have hm := (g.isLink_iff e' a' b').mp hi
    have ha' : (g.vertexEquiv a').1 = f a := hg a'
    have hb' : (g.vertexEquiv b').1 = f b := hg b'
    have he' : (g.edgeEquiv e').1 = e.1 := congrArg Subtype.val (g.edgeEquiv.apply_symm_apply e)
    exact he' ▸ ha' ▸ hb' ▸ hm
  · have liftSurj (J : Set Y) (hJ : BijOn ψ J F) : BijOn f J L := by
      refine ⟨hJ.mapsTo, fun a ha b hb hab => hJ.injOn ha hb (Subtype.ext hab), ?_⟩
      intro z hz
      obtain ⟨a, ha, hfa⟩ := hJ.surjOn (show (⟨z, hLQ hz⟩ : Q) ∈ F from hz)
      exact ⟨a, ha, congrArg Subtype.val hfa⟩
    exact ⟨A, B, hAB, hABd, hAL, hBL, liftSurj A hAψ, liftSurj B hBψ⟩
  · rintro J z (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact heD
    · exact heK
  · let I := f ⁻¹' (discBd D \ {x})
    let O := f ⁻¹' (discBd K \ {y})
    have hIO : bd Y \ f ⁻¹' L = I ∪ O := by
      ext a
      simp only [hbd, I, O, hbD, hbK, mem_union, mem_sdiff, mem_preimage]
      tauto
    have hi : IsPreconnected I := by
      obtain ⟨e, _⟩ := heD
      have hsrc : IsPreconnected (discBd D \ {x}) :=
        GM08.isPreconnected_oArc_sdiff_singleton hD.isOArc_discBd x
      let : PreconnectedSpace (discBd D \ {x} : Set T) := isPreconnected_iff_preconnectedSpace.mp hsrc
      rw [isPreconnected_iff_preconnectedSpace, preconnectedSpace_iff_univ, ← e.symm.surjective.range_eq]
      exact isPreconnected_range e.symm.continuous
    have ho : IsPreconnected O := by
      obtain ⟨e, _⟩ := heK
      have hsrc : IsPreconnected (discBd K \ {y}) :=
        GM08.isPreconnected_oArc_sdiff_singleton hK.isOArc_discBd y
      let : PreconnectedSpace (discBd K \ {y} : Set T) := isPreconnected_iff_preconnectedSpace.mp hsrc
      rw [isPreconnected_iff_preconnectedSpace, preconnectedSpace_iff_univ, ← e.symm.surjective.range_eq]
      exact isPreconnected_range e.symm.continuous
    have hd : Disjoint (f ⁻¹' discBd D) (f ⁻¹' discBd K) :=
      (hDK.mono (discBd_subset D) (discBd_subset K)).preimage f
    have hDc : IsClosed (f ⁻¹' discBd D) := hD.isOArc_discBd.isCompact.isClosed.preimage hf
    have hKc : IsClosed (f ⁻¹' discBd K) := hK.isOArc_discBd.isCompact.isClosed.preimage hf
    have component {I O P Q : Set Y} (hI : I ⊆ P) (hO : O ⊆ Q) (hP : IsClosed P)
        (hQ : IsClosed Q) (hPQ : Disjoint P Q) (hIc : IsPreconnected I)
        {a : Y} (ha : a ∈ I) : connectedComponentIn (I ∪ O) a = I := by
      have hmem := mem_connectedComponentIn (show a ∈ I ∪ O from Or.inl ha)
      refine Subset.antisymm ?_ (hIc.subset_connectedComponentIn ha subset_union_left)
      intro b hb
      rcases connectedComponentIn_subset _ _ hb with hb' | hb'
      · exact hb'
      · obtain ⟨z, _, hzP, hzQ⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
          P Q hP hQ ((connectedComponentIn_subset _ _).trans (union_subset_union hI hO))
          ⟨a, hmem, hI ha⟩ ⟨b, hb, hO hb'⟩
        exact (Set.disjoint_left.mp hPQ hzP hzQ).elim
    have hI (a : Y) (ha : a ∈ I) : connectedComponentIn (I ∪ O) a = I :=
      component (preimage_mono sdiff_subset) (preimage_mono sdiff_subset) hDc hKc hd hi ha
    have hO (a : Y) (ha : a ∈ O) : connectedComponentIn (I ∪ O) a = O :=
      union_comm O I ▸ component (preimage_mono sdiff_subset) (preimage_mono sdiff_subset)
        hKc hDc hd.symm ho ha
    rw [hIO]
    ext Z
    constructor
    · rintro ⟨a, ha | ha, rfl⟩
      · exact Or.inl (hI a ha)
      · exact Or.inr (hO a ha)
    · rintro (rfl | rfl)
      · obtain ⟨z, hz, hzx⟩ := hD.isOArc_discBd.exists_ne x
        obtain ⟨a, rfl⟩ := hfRange (hD_Q hz)
        exact ⟨a, Or.inl ⟨hz, hzx⟩, hI a ⟨hz, hzx⟩⟩
      · obtain ⟨z, hz, hzy⟩ := hK.isOArc_discBd.exists_ne y
        obtain ⟨a, rfl⟩ := hfRange (hK_Q hz)
        exact ⟨a, Or.inr ⟨hz, hzy⟩, hO a ⟨hz, hzy⟩⟩

end Paper2.ExtKNTW18Nest
