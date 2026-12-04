module

public import Paper2.ExtKNTW18Nest.AnnularTransfer
public import Paper2.ExtKNTW18Nest.AnnularFootMerge
import Paper2.ExtKNTW18Nest.AnnularBankOrder
import Paper2.ExtKNTW18Nest.AnnularOpening
import GraphMinor.GM11.Fan
import GraphMinor.GM08.Section6
import GraphMinor.GM07.Section5b
import GraphMinor.GM11.RadialBasics
import GraphMinor.GM11.RadialChord
import GraphMinor.GM12.Section3OneDiscComplement
import GraphMinor.GM12.Section3SubspaceArcs
import GraphMinor.GM12.Section5Side
import GraphMinor.GM12.Section72PushAway
import GraphMinor.GM12.Section73CircleComplement
import GraphMinor.Surface.DiscUnion

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18Leaps

/-- Open a contact between nested discs by enlarging the outer disc across a
short boundary arc. The arc is chosen to avoid the other marked points. The
new slit lies outside the original outer disc except at the contact. -/
theorem exists_slit_of_one_contact {T : Type} [TopologicalSpace T] [T2Space T]
    (hS : IsClosedSurface T) (hSphere : IsSphere T) {D R P : Set T}
    (hR : IsClosedDisc R) (hDR : D ⊆ R) {x : T}
    (hcontact : D ∩ discBd R = {x})
    (hP : P.Finite) (hPR : P ⊆ discBd R) :
    ∃ R' L : Set T, ∃ y : T, ∃ g : discBd R ≃ₜ discBd R',
      IsClosedDisc R' ∧ R ⊆ R' ∧ D ⊆ discInt R' ∧
      IsLineWithEnds L x y ∧ L ⊆ R' ∧ L ∩ R = {x} ∧
      L ∩ D = {x} ∧ L ∩ discBd R' = {y} ∧ y ∉ R ∧ discBd R' ∩ R ⊆ discBd R ∧
      (g ⟨x, (show x ∈ D ∩ discBd R from hcontact.symm ▸ rfl).2⟩).1 = y ∧
      ∀ z : discBd R, z.1 ∈ P → z.1 ≠ x → (g z).1 = z.1 := by
  classical
  have hx : x ∈ D ∩ discBd R := hcontact.symm ▸ rfl
  obtain ⟨A, a, b, hA, hAR, hxA, hAP, hax, hbx, _⟩ :=
    GM12.exists_small_boundary_line hR.isOArc_discBd hx.2
      (hP.sdiff : (P \ {x}).Finite).isClosed (by simp)
  obtain ⟨B, hB, hAB, hAiB⟩ :=
    GM12.exists_complementary_line_in_circle hR.isOArc_discBd hA hAR
  obtain ⟨e, he0, he1⟩ := hA
  have haA : a ∈ A := he0 ▸ (e 0).2
  have hbA : b ∈ A := he1 ▸ (e 1).2
  have hab : a ≠ b := by
    intro heq
    exact (zero_ne_one : (0 : unitInterval) ≠ 1)
      (e.injective (Subtype.ext (he0.trans (heq.trans he1.symm))))
  let K := closure (univ \ R)
  obtain ⟨hK, hKb⟩ := GM12.isClosedDisc_closure_compl_of_sphere hS hSphere hR
  have hRK : R ∩ K = discBd R := by
    rw [← GM11.IsClosedDisc.frontier_eq_discBd hS hR, frontier_eq_closure_inter_closure,
      hR.isClosed.closure_eq, compl_eq_univ_sdiff]
  obtain ⟨F, hF, hFK, hFiK⟩ := GM12.exists_cap_chord hK
    (hKb ▸ hAR haA) (hKb ▸ hAR hbA) hab
  have hAF : A ∩ F = {a, b} := by
    refine subset_antisymm (fun z hz => hFiK.subset ⟨hz.2, hKb ▸ hAR hz.1⟩) ?_
    rintro z (rfl | rfl)
    · exact ⟨haA, hF.left_mem⟩
    · exact ⟨hbA, hF.right_mem⟩
  have hAc : A ⊆ K := hAR.trans (hKb ▸ discBd_subset K)
  obtain ⟨C, hC, _⟩ := disc_oArc K (A ∪ F) hK (union_subset hAc hFK)
    (GM11.isOArc_union ⟨e, he0, he1⟩ hF hAF.subset)
  have hRC : R ∩ C = A := by
    refine subset_antisymm ?_ (fun z hz => ⟨discBd_subset R (hAR hz),
      discBd_subset C (hC.2.2.1.symm ▸ (show z ∈ A ∪ F from Or.inl hz))⟩)
    rintro z ⟨hzR, hzC⟩
    have hzK : z ∈ discBd K := hKb ▸ (hRK ▸ ⟨hzR, hC.1 hzC⟩ : z ∈ discBd R)
    have hzbd : z ∈ discBd C := by
      by_contra h
      exact disjoint_left.mp hC.2.2.2.2.1 ⟨hzC, fun hh => h (hC.2.2.1.symm ▸ hh)⟩ hzK
    rcases (hC.2.2.1 ▸ hzbd : z ∈ A ∪ F) with hz | hz
    · exact hz
    · exact (hFiK ▸ (show z ∈ F ∩ discBd K from ⟨hz, hzK⟩) : z ∈ ({a, b} : Set T)).elim
        (fun h => h.symm ▸ haA) (fun h => h.symm ▸ hbA)
  let R' := R ∪ C
  obtain ⟨hR', hUnion⟩ := disc_union R C A a b hR hC.2.1 ⟨e, he0, he1⟩ hRC hAR
    (hC.2.2.1.symm ▸ subset_union_left)
  have hRb : discBd R' = B ∪ F := by
    rw [show R' = R ∪ C from rfl, hUnion, hC.2.2.1, ← hAB]
    ext z
    have hBF : z ∈ F → z ∈ A → z ∈ ({a, b} : Set T) := fun hf ha => hAF ▸ ⟨ha, hf⟩
    have hBA : z ∈ B → z ∈ A → z ∈ ({a, b} : Set T) := fun hb ha => hAiB ▸ ⟨ha, hb⟩
    have hEnd : z ∈ ({a, b} : Set T) → z ∈ B := fun hz =>
      hz.elim (· ▸ hB.left_mem) (· ▸ hB.right_mem)
    simp only [mem_union, mem_sdiff]
    tauto
  obtain ⟨f, hf0, hf1⟩ := hF
  let j : A ≃ₜ F := e.symm.trans f
  have hjₐ (ha : a ∈ A) : (j ⟨a, ha⟩).1 = a := by
    have he' : e.symm ⟨a, ha⟩ = 0 := e.symm_apply_eq.mpr (Subtype.ext he0).symm
    change (f (e.symm ⟨a, ha⟩)).1 = a
    rw [he', hf0]
  have hjᵦ (hb : b ∈ A) : (j ⟨b, hb⟩).1 = b := by
    have he' : e.symm ⟨b, hb⟩ = 1 := e.symm_apply_eq.mpr (Subtype.ext he1).symm
    change (f (e.symm ⟨b, hb⟩)).1 = b
    rw [he', hf1]
  let y := (j ⟨x, hxA⟩).1
  have hyF : y ∈ F := (j ⟨x, hxA⟩).2
  have hxyab : y ∉ ({a, b} : Set T) := by
    have ha : a ∈ A := he0 ▸ (e 0).2
    have hb : b ∈ A := he1 ▸ (e 1).2
    rintro (heq | heq)
    · exact hax (congrArg Subtype.val (j.injective (Subtype.ext (heq.trans (hjₐ ha).symm)))).symm
    · exact hbx (congrArg Subtype.val (j.injective (Subtype.ext (heq.trans (hjᵦ hb).symm)))).symm
  have hyR : y ∉ R := by
    intro hy
    exact hxyab (hFiK ▸ ⟨hyF, hKb ▸ (hRK ▸ ⟨hy, hFK hyF⟩ : y ∈ discBd R)⟩)
  have hxy : x ≠ y := fun h => hyR (h ▸ hDR hx.1)
  obtain ⟨L, hL, hLC, hLb⟩ := GM12.exists_cap_chord hC.2.1
    (hC.2.2.1.symm ▸ (show x ∈ A ∪ F from Or.inl hxA))
    (hC.2.2.1.symm ▸ (show y ∈ A ∪ F from Or.inr hyF)) hxy
  have hLR : L ∩ R = {x} := by
    refine subset_antisymm ?_ (fun _ hz => ⟨hz ▸ hL.left_mem, hz ▸ hDR hx.1⟩)
    rintro z ⟨hzL, hzR⟩
    have hzA := hRC ▸ (show z ∈ R ∩ C from ⟨hzR, hLC hzL⟩)
    rcases (hLb ▸ (show z ∈ L ∩ discBd C from ⟨hzL, hC.2.2.1.symm ▸ Or.inl hzA⟩) :
      z ∈ ({x, y} : Set T)) with rfl | rfl
    · rfl
    · exact (hyR hzR).elim
  have hxR' : x ∉ discBd R' := by
    rw [hRb]
    rintro (hxB | hxF)
    · exact (hAiB ▸ (show x ∈ A ∩ B from ⟨hxA, hxB⟩) : x ∈ ({a, b} : Set T)).elim
        (fun h => hax h.symm) (fun h => hbx h.symm)
    · exact (hAF ▸ (show x ∈ A ∩ F from ⟨hxA, hxF⟩) : x ∈ ({a, b} : Set T)).elim
        (fun h => hax h.symm) (fun h => hbx h.symm)
  have hLR' : L ∩ discBd R' = {y} := by
    refine subset_antisymm ?_ (fun _ hz => ⟨hz ▸ hL.right_mem, hz ▸ (hRb.symm ▸ Or.inr hyF)⟩)
    rintro z ⟨hzL, hzR⟩
    rcases (hRb ▸ hzR : z ∈ B ∪ F) with hzB | hzF
    · have heq := hLR ▸ (show z ∈ L ∩ R from ⟨hzL, discBd_subset R (hAB ▸ Or.inr hzB)⟩)
      exact (hxR' (heq ▸ hzR)).elim
    · exact (hLb ▸ (show z ∈ L ∩ discBd C from ⟨hzL, hC.2.2.1.symm ▸ Or.inr hzF⟩) :
        z ∈ ({x, y} : Set T)).resolve_left (fun heq => hxR' (heq ▸ hzR))
  have hD' : D ⊆ discInt R' := by
    intro z hz
    refine ⟨Or.inl (hDR hz), fun hz' => ?_⟩
    rcases (hRb ▸ hz' : z ∈ B ∪ F) with hzB | hzF
    · have heq := hcontact ▸ (show z ∈ D ∩ discBd R from ⟨hz, hAB ▸ Or.inr hzB⟩)
      exact hxR' (heq ▸ hz')
    · have hzK := hFK hzF
      have heq := hcontact ▸ (show z ∈ D ∩ discBd R from ⟨hz, hRK ▸ ⟨hDR hz, hzK⟩⟩)
      exact hxR' (heq ▸ hz')
  -- Glue the replacement arc homeomorphism to the identity on its complement.
  let m : T → T := fun z => if hz : z ∈ A then (j ⟨z, hz⟩).1 else z
  have hmA (z : T) (hz : z ∈ A) : m z = (j ⟨z, hz⟩).1 := dite_eq_left hz
  have hmB (z : T) (hz : z ∈ B) : m z = z := by
    by_cases ha : z ∈ A
    · rcases (hAiB ▸ (show z ∈ A ∩ B from ⟨ha, hz⟩) : z ∈ ({a, b} : Set T)) with rfl | rfl
      · exact (hmA _ ha).trans (hjₐ ha)
      · exact (hmA _ ha).trans (hjᵦ ha)
    · exact dite_eq_right ha
  have hmcA : ContinuousOn m A := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp j.continuous).congr fun z => (hmA z.1 z.2).symm)
  have hmcB : ContinuousOn m B := continuous_id.continuousOn.congr hmB
  have hmc : ContinuousOn m (discBd R) := hAB ▸
    hmcA.union_of_isClosed hmcB (IsLineWithEnds.isCompact ⟨e, he0, he1⟩).isClosed hB.isCompact.isClosed
  have hmAimg : m '' A = F := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [hmA v hv]
      exact (j ⟨v, hv⟩).2
    · intro hz
      let v := j.symm ⟨z, hz⟩
      exact ⟨v.1, v.2, (hmA v.1 v.2).trans (congrArg Subtype.val (j.apply_symm_apply ⟨z, hz⟩))⟩
  have hmBimg : m '' B = B := by
    rw [image_congr hmB]
    exact image_id B
  have hmim : m '' discBd R = discBd R' := by
    rw [← hAB, image_union, hmAimg, hmBimg, hRb, union_comm]
  have hmiA : InjOn m A := fun z hz v hv heq =>
    congrArg Subtype.val (j.injective (Subtype.ext ((hmA z hz).symm.trans (heq.trans (hmA v hv)))))
  have hmiAB {z v : T} (hz : z ∈ A) (hv : v ∈ B) (heq : m z = m v) : z = v := by
    have hvF : v ∈ F := (heq.trans (hmB v hv)) ▸ (hmA z hz).symm ▸ (j ⟨z, hz⟩).2
    have hvR : v ∈ R := discBd_subset R (hAB ▸ Or.inr hv)
    have hv' : v ∈ ({a, b} : Set T) :=
      hFiK ▸ ⟨hvF, hKb ▸ (hRK ▸ ⟨hvR, hFK hvF⟩ : v ∈ discBd R)⟩
    have hvA : v ∈ A := hv'.elim (fun h => h.symm ▸ (he0 ▸ (e 0).2))
      (fun h => h.symm ▸ (he1 ▸ (e 1).2))
    exact hmiA hz hvA heq
  have hmi : InjOn m (discBd R) := by
    rw [← hAB]
    intro z hz v hv heq
    rcases hz with hz | hz <;> rcases hv with hv | hv
    · exact hmiA hz hv heq
    · exact hmiAB hz hv heq
    · exact (hmiAB hv hz heq.symm).symm
    · exact (hmB z hz).symm.trans (heq.trans (hmB v hv))
  let m' : discBd R → discBd R' := fun z => ⟨m z.1, hmim ▸ mem_image_of_mem _ z.2⟩
  have hmc' : Continuous m' := (continuousOn_iff_continuous_domRestrict.mp hmc).subtype_mk _
  have hbij : Function.Bijective m' := by
    refine ⟨fun z v heq => Subtype.ext (hmi z.2 v.2 (congrArg Subtype.val heq)), ?_⟩
    intro z
    obtain ⟨v, hv, heq⟩ := (hmim.symm ▸ z.2 : z.1 ∈ m '' discBd R)
    exact ⟨⟨v, hv⟩, Subtype.ext heq⟩
  have : CompactSpace (discBd R) := isCompact_iff_compactSpace.mp hR.isOArc_discBd.isCompact
  let g := (Equiv.ofBijective m' hbij).toHomeomorphOfContinuousClosed hmc' hmc'.isClosedMap
  refine ⟨R', L, y, g, hR', subset_union_left, hD', hL, hLC.trans subset_union_right,
    hLR, ?_, hLR', hyR, ?_, hmA x hxA, ?_⟩
  · exact subset_antisymm (fun z hz => hLR ▸ (show z ∈ L ∩ R from ⟨hz.1, hDR hz.2⟩))
      (fun _ hz => ⟨hz ▸ hL.left_mem, hz ▸ hx.1⟩)
  · rintro z ⟨hz, hzR⟩
    rcases (hRb ▸ hz : z ∈ B ∪ F) with hzB | hzF
    · exact hAB ▸ Or.inr hzB
    · exact hRK ▸ ⟨hzR, hFK hzF⟩
  · intro z hzP hzx
    have hzB : z.1 ∈ B := (hAB.symm ▸ hPR hzP : z.1 ∈ A ∪ B).resolve_left
      (fun hzA => disjoint_left.mp hAP hzA ⟨hzP, hzx⟩)
    exact hmB z.1 hzB

/-- The exterior cap construction supplies the normal slit and the two
disjoint caps used by the annular opening of a stripped drawing. -/
theorem exists_annular_caps_of_one_contact {T : Type} [TopologicalSpace T] [T2Space T]
    (hS : IsClosedSurface T) (hSphere : IsSphere T) (M : Drawing T) {D R P : Set T}
    (hR : IsClosedDisc R) (hDR : D ⊆ R) {x : T}
    (hcontact : D ∩ discBd R = {x}) (hxM : x ∈ M.V)
    (hMR : M.U ⊆ R) (hnR : M.IsNormal (discBd R))
    (hP : P.Finite) (hPR : P ⊆ discBd R) :
    ∃ K L : Set T, ∃ y : T, ∃ g : discBd R ≃ₜ discBd K,
      IsClosedDisc K ∧ Disjoint D K ∧ Disjoint (discInt K) M.U ∧ M.IsNormal (discBd K) ∧
      IsLineWithEnds L x y ∧ y ∈ discBd K ∧ y ∉ M.U ∧ L ∩ D = {x} ∧ L ∩ K = {y} ∧
      L ∩ M.U ⊆ M.V ∩ {x} ∧
      (g ⟨x, (show x ∈ D ∩ discBd R from hcontact.symm ▸ rfl).2⟩).1 = y ∧
      (∀ z : discBd R, z.1 ∈ P → z.1 ≠ x → (g z).1 = z.1) ∧
      (discBd R ∩ M.V ⊆ P → discBd K ∩ M.V = (discBd R ∩ M.V) \ {x}) := by
  obtain ⟨R', L, y, g, hR', hRR', hDR', hL, hLR', hLR, hLD, hLb, hyR, hbR, hgx, hg⟩ :=
    exists_slit_of_one_contact hS hSphere hR hDR hcontact hP hPR
  let K := closure (univ \ R')
  obtain ⟨hK, hKb⟩ := GM12.isClosedDisc_closure_compl_of_sphere hS hSphere hR'
  have hRK : R' ∩ K = discBd R' := by
    rw [← GM11.IsClosedDisc.frontier_eq_discBd hS hR', frontier_eq_closure_inter_closure,
      hR'.isClosed.closure_eq, compl_eq_univ_sdiff]
  have hxD : x ∈ D := (show x ∈ D ∩ discBd R from hcontact.symm ▸ rfl).1
  have hDK : Disjoint D K := disjoint_left.mpr fun z hz hzK =>
    (hDR' hz).2 (hRK ▸ ⟨(hDR' hz).1, hzK⟩)
  refine ⟨K, L, y, g.trans (Homeomorph.setCongr hKb.symm), hK, hDK, ?_, ?_, hL,
    hKb ▸ (show y ∈ discBd R' from (hLb.symm ▸ rfl : y ∈ L ∩ discBd R').2),
    fun hy => hyR (hMR hy), hLD, ?_, ?_, hgx, hg, ?_⟩
  · exact disjoint_left.mpr fun z hz hzM => hz.2 (hKb ▸ (hRK ▸ ⟨hRR' (hMR hzM), hz.1⟩ : z ∈ discBd R'))
  · exact fun z hz => hnR ⟨hbR ⟨hKb.symm ▸ hz.1, hMR hz.2⟩, hz.2⟩
  · ext z
    rw [← hLb, ← hRK]
    exact ⟨fun hz => ⟨hz.1, hLR' hz.1, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩
  · rintro z ⟨hz, hzM⟩
    have heq := hLR ▸ (show z ∈ L ∩ R from ⟨hz, hMR hzM⟩)
    exact ⟨heq ▸ hxM, heq⟩
  · intro hmark
    refine subset_antisymm ?_ ?_
    · rintro z ⟨hzK, hzM⟩
      exact ⟨⟨hbR ⟨hKb.symm ▸ hzK, hMR (M.V_subset_U hzM)⟩, hzM⟩,
        fun heq => disjoint_left.mp hDK (heq.symm ▸ hxD) (discBd_subset K hzK)⟩
    · rintro z ⟨⟨hzR, hzM⟩, hzx⟩
      have heq : (g ⟨z, hzR⟩).1 = z := hg ⟨z, hzR⟩ (hmark ⟨hzR, hzM⟩) hzx
      exact ⟨hKb ▸ (heq ▸ (g ⟨z, hzR⟩).2), hzM⟩

/-- Adjoin an edge along a slit bank. Its first endpoint already belongs to
the drawing and the rest of the line misses the drawing. -/
theorem add_slit_edge {T : Type} [TopologicalSpace T] [T2Space T]
    (H : Drawing T) {A : Set T} {a b : T} (hA : IsLineWithEnds A a b) (hab : a ≠ b)
    (ha : a ∈ H.V) (hcap : A ∩ H.U ⊆ {a}) :
    ∃ H' : Drawing T, H'.V = insert b H.V ∧ H'.E = insert (A \ {a, b}) H.E ∧
      H.toGraph ≤ H'.toGraph ∧ H'.toGraph.IsLink (A \ {a, b}) a b := by
  let B := GM11.lineDrawing hA hab
  have hmeet : H.U ∩ B.U ⊆ H.V ∩ B.V := by
    rintro z ⟨hzH, hzB⟩
    have heq : z = a := hcap ⟨hzB, hzH⟩
    exact ⟨heq ▸ ha, heq ▸ (show a ∈ ({a, b} : Set T) from Or.inl rfl)⟩
  let H' := H.glue B hmeet
  have hV : H'.V = H.V ∪ {a, b} := rfl
  have hE : H'.E = H.E ∪ {A \ {a, b}} := by
    rw [Drawing.glue_E, GM11.lineDrawing_E]
  refine ⟨H', ?_, ?_, ?_, ?_⟩
  · rw [hV]
    ext z
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (hz | rfl | rfl)
      · exact Or.inr hz
      · exact Or.inr ha
      · exact Or.inl rfl
    · rintro (rfl | hz)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl hz
  · rw [hE, union_comm]
    exact (insert_eq _ _).symm
  · refine ⟨fun z hz => (show z ∈ H'.V from hV.symm ▸ Or.inl hz), ?_⟩
    rintro e u v ⟨he, hu, hv, heUV⟩
    refine ⟨hE.symm ▸ Or.inl he, hV.symm ▸ Or.inl hu, hV.symm ▸ Or.inl hv, ?_⟩
    rw [hV, ← heUV]
    refine subset_antisymm ?_ (inter_subset_inter_right _ subset_union_left)
    rintro z ⟨hz, hzV | hzB⟩
    · exact ⟨hz, hzV⟩
    · exact ⟨hz, (hmeet ⟨H.closure_subset_U he hz, B.V_subset_U hzB⟩).1⟩
  · refine ⟨hE.symm ▸ Or.inr rfl, hV.symm ▸ Or.inr (Or.inl rfl),
      hV.symm ▸ Or.inr (Or.inr rfl), ?_⟩
    rw [GM11.closure_sdiff_pair hA, hV]
    refine subset_antisymm ?_ ?_
    · rintro z ⟨hzA, hzH | hzpair⟩
      · exact Or.inl (hcap ⟨hzA, H.V_subset_U hzH⟩)
      · exact hzpair
    · rintro z (rfl | rfl)
      · exact ⟨hA.left_mem, Or.inr (Or.inl rfl)⟩
      · exact ⟨hA.right_mem, Or.inr (Or.inr rfl)⟩

/-- The compact line lifting a slit has as ends the lifts of the original ends. -/
theorem lift_slit_line_with_ends {T Y : Type} [TopologicalSpace T] [T2Space T]
    [TopologicalSpace Y] {f : Y → T} (hf : Continuous f)
    {A : Set Y} {L : Set T} {x y : T} (hA : IsLine A)
    (hL : IsLineWithEnds L x y) (hbij : BijOn f A L) :
    ∃ a b : Y, a ∈ A ∧ b ∈ A ∧ f a = x ∧ f b = y ∧ IsLineWithEnds A a b := by
  obtain ⟨a, ha, hax⟩ := hbij.surjOn hL.left_mem
  obtain ⟨b, hb, hby⟩ := hbij.surjOn hL.right_mem
  have hfb : Function.Bijective (fun z : A => (⟨f z.1, hbij.mapsTo z.2⟩ : L)) := by
    refine ⟨fun z v h => Subtype.ext (hbij.injOn z.2 v.2 (congrArg Subtype.val h)), ?_⟩
    intro z
    obtain ⟨v, hv, he⟩ := hbij.surjOn z.2
    exact ⟨⟨v, hv⟩, Subtype.ext he⟩
  let fb : A → L := fun z => ⟨f z.1, hbij.mapsTo z.2⟩
  have hfc : Continuous fb := (hf.comp continuous_subtype_val).subtype_mk _
  obtain ⟨eA⟩ := hA
  have : CompactSpace A := eA.compactSpace
  let e := (Equiv.ofBijective fb hfb).toHomeomorphOfContinuousClosed hfc hfc.isClosedMap
  obtain ⟨g, hg0, hg1⟩ := hL
  have hline : IsLineWithEnds A a b := by
    refine ⟨g.trans e.symm, ?_, ?_⟩
    · change (e.symm (g 0)).1 = a
      have he : g 0 = e ⟨a, ha⟩ := Subtype.ext (hg0.trans hax.symm)
      rw [he, e.symm_apply_apply]
    · change (e.symm (g 1)).1 = b
      have he : g 1 = e ⟨b, hb⟩ := Subtype.ext (hg1.trans hby.symm)
      rw [he, e.symm_apply_apply]
  exact ⟨a, b, ha, hb, hax, hby, hline⟩

/-- A chosen lift of the slit joins the corresponding old and new endpoints.
Joining along this lift adds the pendant incidence used to identify them. -/
theorem add_slit_edge_of_projection {T Y : Type} [TopologicalSpace T] [T2Space T]
    [TopologicalSpace Y] [T2Space Y] (M : Drawing T) (H : Drawing Y) {f : Y → T}
    (hf : Continuous f) (hH : H.IsProper) (hV : H.V = f ⁻¹' M.V)
    {A : Set Y} {L : Set T} {x y : T} (hA : IsLine A) (hAb : A ⊆ bd Y)
    (hL : IsLineWithEnds L x y) (hxy : x ≠ y) (hbij : BijOn f A L)
    (hx : x ∈ M.V) (hLM : L ∩ M.U ⊆ {x}) :
    ∃ a b : Y, a ∈ A ∧ b ∈ A ∧ f a = x ∧ f b = y ∧ IsLineWithEnds A a b ∧
      ∃ H' : Drawing Y, H'.V = insert b H.V ∧ H'.E = insert (A \ {a, b}) H.E ∧
        H.toGraph ≤ H'.toGraph ∧ H'.toGraph.IsLink (A \ {a, b}) a b := by
  obtain ⟨a, b, ha, hb, hax, hby, hline⟩ := lift_slit_line_with_ends hf hA hL hbij
  have hab : a ≠ b := fun h => hxy (hax.symm.trans (h ▸ hby))
  have haH : a ∈ H.V := hV.symm ▸ (show f a ∈ M.V from hax.symm ▸ hx)
  refine ⟨a, b, ha, hb, hax, hby, hline, add_slit_edge H hline hab haH ?_⟩
  rintro z ⟨hz, hzU⟩
  have hzV := (hV ▸ hH ⟨hAb hz, hzU⟩ : z ∈ f ⁻¹' M.V)
  have heq : f z = x := hLM ⟨hbij.mapsTo hz, M.V_subset_U hzV⟩
  exact hbij.injOn hz ha (heq.trans hax.symm)

/-- The augmented drawing has the old and outer bank vertices on its
boundary, together with the chosen new slit endpoint. -/
theorem slit_augmented_boundary_vertices {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y]
    (M : Drawing T) (H H' : Drawing Y) {f : Y → T} {D K L : Set T} {x : T} {b : Y}
    (hV : H.V = f ⁻¹' M.V) (hV' : H'.V = insert b H.V) (hb : b ∈ bd Y)
    (hbd : bd Y = f ⁻¹' (discBd D ∪ discBd K ∪ L)) (hx : x ∈ discBd D)
    (hLM : L ∩ M.U ⊆ {x}) :
    H'.V ∩ bd Y = f ⁻¹' (discBd D ∩ M.V) ∪ f ⁻¹' (discBd K ∩ M.V) ∪ {b} := by
  ext z
  constructor
  · rintro ⟨hz, hzbd⟩
    rcases mem_insert_iff.mp (hV' ▸ hz) with rfl | hz
    · exact Or.inr rfl
    · have hzM := (hV ▸ hz : z ∈ f ⁻¹' M.V)
      rcases (hbd ▸ hzbd : z ∈ f ⁻¹' (discBd D ∪ discBd K ∪ L)) with (hzD | hzK) | hzL
      · exact Or.inl (Or.inl ⟨hzD, hzM⟩)
      · exact Or.inl (Or.inr ⟨hzK, hzM⟩)
      · have heq : f z = x := hLM ⟨hzL, M.V_subset_U hzM⟩
        exact Or.inl (Or.inl ⟨heq.symm ▸ hx, hzM⟩)
  · rintro ((⟨hzD, hzM⟩ | ⟨hzK, hzM⟩) | rfl)
    · exact ⟨hV'.symm ▸ Or.inr (hV.symm ▸ hzM), hbd.symm ▸ Or.inl (Or.inl hzD)⟩
    · exact ⟨hV'.symm ▸ Or.inr (hV.symm ▸ hzM), hbd.symm ▸ Or.inl (Or.inr hzK)⟩
    · exact ⟨hV'.symm ▸ Or.inl rfl, hb⟩

/-- An endpoint of a slit bank is in the closure of the punctured cuff
on its own side. A neighbourhood of this endpoint avoids the other slit
bank and the preimage of the other cuff. -/
theorem slit_end_mem_cuff_closure {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y] [T2Space Y]
    {f : Y → T} (hf : Continuous f) {P A B I O : Set Y} {K : Set T} {a b : Y}
    (hP : IsOArc P) (hA : IsLineWithEnds A a b) (hAP : A ⊆ P)
    (hB : IsClosed B) (hAB : Disjoint A B) (hparts : P \ (A ∪ B) = I ∪ O)
    (hK : IsClosed K) (hO : MapsTo f O K) (ha : f a ∉ K) : a ∈ closure I := by
  obtain ⟨C, hC, hAC, hpair⟩ := GM12.exists_complementary_line_in_circle hP hA hAP
  have haC : a ∈ closure (C \ {a, b}) := (GM11.closure_sdiff_pair hC).symm ▸ hC.left_mem
  rw [mem_closure_iff] at haC ⊢
  intro U hU haU
  let Q := (B ∪ f ⁻¹' K)ᶜ
  have hQ : IsOpen Q := (hB.union (hK.preimage hf)).isOpen_compl
  have haQ : a ∈ Q := by
    rintro (haB | haK)
    · exact disjoint_left.mp hAB hA.left_mem haB
    · exact ha haK
  obtain ⟨z, ⟨hzU, hzQ⟩, hzC, hzpair⟩ := haC (U ∩ Q) (hU.inter hQ) ⟨haU, haQ⟩
  have hzB : z ∉ B := fun h => hzQ (Or.inl h)
  have hzA : z ∉ A := fun h => hzpair (hpair ▸ ⟨h, hzC⟩)
  have hzI : z ∈ I := (hparts ▸ (show z ∈ P \ (A ∪ B) from
    ⟨hAC ▸ Or.inr hzC, fun h => h.elim hzA hzB⟩) : z ∈ I ∪ O).resolve_right
    (fun h => hzQ (Or.inr (hO h)))
  exact ⟨z, hzU, hzI⟩

/-- Both slit lines have one endpoint on each bank. Each endpoint belongs to
the closure of its punctured bank, and the endpoints exhaust its fibre. -/
theorem opened_annular_slit_endpoints {T Y : Type} [TopologicalSpace T] [T2Space T]
    [TopologicalSpace Y] [T2Space Y] {f : Y → T} (hf : Continuous f) (hP : IsOArc (bd Y))
    {D K L : Set T} (hD : IsClosedDisc D) (hK : IsClosedDisc K) (hDK : Disjoint D K)
    {x y : T} (hL : IsLineWithEnds L x y) (hx : x ∈ discBd D) (hy : y ∈ discBd K)
    (hLD : L ∩ D = {x}) (hLK : L ∩ K = {y})
    (hbd : bd Y = f ⁻¹' (discBd D ∪ discBd K ∪ L))
    {A B : Set Y} (hAB : A ∪ B = f ⁻¹' L) (hdis : Disjoint A B)
    (hA : IsLine A) (hB : IsLine B) (hAf : BijOn f A L) (hBf : BijOn f B L) :
    ∃ a b c d : Y, IsLineWithEnds A a b ∧ IsLineWithEnds B c d ∧
      f a = x ∧ f b = y ∧ f c = x ∧ f d = y ∧
      f ⁻¹' {x} = {a, c} ∧ f ⁻¹' {y} = {b, d} ∧
      a ∈ closure (f ⁻¹' (discBd D \ {x})) ∧ c ∈ closure (f ⁻¹' (discBd D \ {x})) ∧
      b ∈ closure (f ⁻¹' (discBd K \ {y})) ∧ d ∈ closure (f ⁻¹' (discBd K \ {y})) := by
  obtain ⟨a, b, ha, hb, hax, hby, hAl⟩ := lift_slit_line_with_ends hf hA hL hAf
  obtain ⟨c, d, hc, hd, hcx, hdy, hBl⟩ := lift_slit_line_with_ends hf hB hL hBf
  have hAY : A ⊆ bd Y := fun z hz => hbd.symm ▸ Or.inr (hAB ▸ Or.inl hz : z ∈ f ⁻¹' L)
  have hBY : B ⊆ bd Y := fun z hz => hbd.symm ▸ Or.inr (hAB ▸ Or.inr hz : z ∈ f ⁻¹' L)
  let I := f ⁻¹' (discBd D \ {x})
  let O := f ⁻¹' (discBd K \ {y})
  have hparts : bd Y \ (A ∪ B) = I ∪ O := by
    rw [hAB, hbd]
    ext z
    change (f z ∈ (discBd D ∪ discBd K ∪ L) ∧ f z ∉ L) ↔ f z ∈ (discBd D \ {x}) ∪ (discBd K \ {y})
    constructor
    · rintro ⟨(hz | hz) | hz, hn⟩
      · exact Or.inl ⟨hz, fun h => hn (h.symm ▸ hL.left_mem)⟩
      · exact Or.inr ⟨hz, fun h => hn (h.symm ▸ hL.right_mem)⟩
      · exact (hn hz).elim
    · rintro (⟨hz, hn⟩ | ⟨hz, hn⟩)
      · exact ⟨Or.inl (Or.inl hz), fun hl => hn (hLD ▸ ⟨hl, discBd_subset D hz⟩)⟩
      · exact ⟨Or.inl (Or.inr hz), fun hl => hn (hLK ▸ ⟨hl, discBd_subset K hz⟩)⟩
  have hxK : x ∉ discBd K := fun h => disjoint_left.mp hDK (discBd_subset D hx) (discBd_subset K h)
  have hyD : y ∉ discBd D := fun h => disjoint_left.mp hDK (discBd_subset D h) (discBd_subset K hy)
  have hI : MapsTo f I (discBd D) := fun _ hz => hz.1
  have hO : MapsTo f O (discBd K) := fun _ hz => hz.1
  have hDcl := hD.isOArc_discBd.isCompact.isClosed
  have hKcl := hK.isOArc_discBd.isCompact.isClosed
  have hparts' := (congrArg (fun Z => bd Y \ Z) (union_comm B A)).trans hparts
  have haI : a ∈ closure I := slit_end_mem_cuff_closure hf hP hAl hAY hBl.isCompact.isClosed
    hdis hparts hKcl hO (hax.symm ▸ hxK)
  have hbO : b ∈ closure O := slit_end_mem_cuff_closure hf hP hAl.symm hAY hBl.isCompact.isClosed
    hdis (hparts.trans (union_comm I O)) hDcl hI (hby.symm ▸ hyD)
  have hcI : c ∈ closure I := slit_end_mem_cuff_closure hf hP hBl hBY hAl.isCompact.isClosed
    hdis.symm hparts' hKcl hO (hcx.symm ▸ hxK)
  have hdO : d ∈ closure O := slit_end_mem_cuff_closure hf hP hBl.symm hBY hAl.isCompact.isClosed
    hdis.symm (hparts'.trans (union_comm I O)) hDcl hI (hdy.symm ▸ hyD)
  have hfibre {v : T} (hv : v ∈ L) {u w : Y} (hu : u ∈ A) (hw : w ∈ B)
      (huv : f u = v) (hwv : f w = v) : f ⁻¹' {v} = {u, w} := by
    ext z
    constructor
    · intro hz
      have hzv : f z = v := hz
      have hzL : f z ∈ L := hzv.symm ▸ hv
      rcases (hAB.symm ▸ (show z ∈ f ⁻¹' L from hzL) : z ∈ A ∪ B) with h | h
      · exact Or.inl (hAf.injOn h hu (hzv.trans huv.symm))
      · exact Or.inr (hBf.injOn h hw (hzv.trans hwv.symm))
    · rintro (rfl | rfl)
      · exact huv
      · exact hwv
  exact ⟨a, b, c, d, hAl, hBl, hax, hby, hcx, hdy, hfibre hL.left_mem ha hc hax hcx,
    hfibre hL.right_mem hb hd hby hdy, haI, hcI, hbO, hdO⟩

private def Before (I J : Set ℝ) : Prop := ∀ x ∈ I, ∀ y ∈ J, x < y

private def Touch (I J : Set ℝ) : Prop := (I ∩ closure J).Nonempty ∨ (J ∩ closure I).Nonempty

private theorem before_or_reverse {I J : Set ℝ} (hI : IsConnected I) (hJ : IsConnected J)
    (hIJ : Disjoint I J) : Before I J ∨ Before J I := by
  have key {A B : Set ℝ} (hA : OrdConnected A) (hB : OrdConnected B) (hAB : Disjoint A B)
      {a b : ℝ} (ha : a ∈ A) (hb : b ∈ B) (hab : a < b) : Before A B := by
    intro x hx y hy
    have hxb : x < b := lt_of_not_ge fun h => disjoint_left.mp hAB (hA.out ha hx ⟨hab.le, h⟩) hb
    exact lt_of_not_ge fun h => disjoint_left.mp hAB hx (hB.out hy hb ⟨h, hxb.le⟩)
  obtain ⟨a, ha⟩ := hI.1
  obtain ⟨b, hb⟩ := hJ.1
  have hab : a ≠ b := fun h => disjoint_left.mp hIJ ha (h.symm ▸ hb)
  rcases lt_or_gt_of_ne hab with h | h
  · exact Or.inl (key hI.2.ordConnected hJ.2.ordConnected hIJ ha hb h)
  · exact Or.inr (key hJ.2.ordConnected hI.2.ordConnected hIJ.symm hb ha h)

private theorem not_touch_of_between {I J K : Set ℝ} (hJ : J.Nonempty)
    (hIJ : Before I J) (hJK : Before J K) : ¬ Touch I K := by
  obtain ⟨b, hb⟩ := hJ
  have hI : closure I ⊆ Iic b := closure_minimal (fun x hx => (hIJ x hx b hb).le) isClosed_Iic
  have hK : closure K ⊆ Ici b := closure_minimal (fun x hx => (hJK b hb x hx).le) isClosed_Ici
  rintro (⟨x, hx, hxK⟩ | ⟨x, hx, hxI⟩)
  · exact (hIJ x hx b hb).not_ge (hK hxK)
  · exact (hJK b hb x hx).not_ge (hI hxI)

private theorem continue_bank_order {I J K : Set ℝ} (hI : IsConnected I) (hJ : IsConnected J)
    (hK : IsConnected K) (hIK : Disjoint I K) (hJK : Disjoint J K)
    (hIJt : Touch I J) (hJKt : Touch J K) (hIJ : Before I J) : Before J K := by
  rcases before_or_reverse hJ hK hJK with h | h
  · exact h
  rcases before_or_reverse hI hK hIK with h' | h'
  · exact (not_touch_of_between hK.1 h' h hIJt).elim
  · exact (not_touch_of_between hI.1 h' hIJ (hJKt.elim Or.inr Or.inl)).elim

/-- The two slit lines connect alternate ends of the punctured banks. Cutting
the boundary circle at an interior point of one slit therefore orders its
first endpoint, the inner bank, the opposite slit ends, the outer bank and
its last endpoint in sequence, up to reversing the orientation. -/
theorem slit_bank_extreme_angles {A B I O : Set Circle} {a b c d : Circle}
    (hA : IsLineWithEnds A a b) (hB : IsLineWithEnds B c d)
    (hI : IsConnected I) (hO : IsConnected O)
    (hAI : Disjoint A I) (hAO : Disjoint A O) (hAB : Disjoint A B)
    (hBI : Disjoint B I) (hBO : Disjoint B O) (hIO : Disjoint I O)
    (haI : a ∈ closure I) (hcI : c ∈ closure I)
    (hbO : b ∈ closure O) (hdO : d ∈ closure O) :
    ∃ α ∈ A, α ≠ a ∧ α ≠ b ∧
      (((∀ x ∈ I, α.angleDiff a < α.angleDiff x ∧ α.angleDiff x < α.angleDiff c) ∧
        (∀ z ∈ O, α.angleDiff d < α.angleDiff z ∧ α.angleDiff z < α.angleDiff b) ∧
        (∀ x ∈ I, ∀ z ∈ O, α.angleDiff x < α.angleDiff z) ∧
        α.angleDiff c < α.angleDiff d) ∨
       (∀ x ∈ I, α.angleDiff c < α.angleDiff x ∧ α.angleDiff x < α.angleDiff a) ∧
        (∀ z ∈ O, α.angleDiff b < α.angleDiff z ∧ α.angleDiff z < α.angleDiff d) ∧
        (∀ x ∈ I, ∀ z ∈ O, α.angleDiff z < α.angleDiff x) ∧
        α.angleDiff d < α.angleDiff c) := by
  obtain ⟨e, he0, he1⟩ := hA
  let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let α := (e t).1
  have hαa : α ≠ a := fun h => by
    have ht : t = 0 := e.injective (Subtype.ext (h.trans he0.symm))
    have := congrArg Subtype.val ht
    norm_num [t] at this
  have hαb : α ≠ b := fun h => by
    have ht : t = 1 := e.injective (Subtype.ext (h.trans he1.symm))
    have := congrArg Subtype.val ht
    norm_num [t] at this
  have hαA : α ∈ A := (e t).2
  obtain ⟨L, R, hL, hR, hLR, hiLR⟩ := (show IsLineWithEnds A a b from ⟨e, he0, he1⟩).split hαA hαa hαb
  let S := L \ {α}
  let T := R \ {α}
  have haS : a ∈ S := ⟨hL.left_mem, hαa.symm⟩
  have hbT : b ∈ T := ⟨hR.right_mem, hαb.symm⟩
  have hS : IsConnected S := ⟨⟨a, haS⟩, GM11.IsLineWithEnds.isPreconnected_sdiff hL.symm⟩
  have hT : IsConnected T := ⟨⟨b, hbT⟩, GM11.IsLineWithEnds.isPreconnected_sdiff hR⟩
  have hB' : IsConnected B := by
    obtain ⟨f, hf, hr, _, _⟩ := hB.exists_arc
    rw [← hr]
    exact ⟨range_nonempty f, isPreconnected_range hf.1⟩
  have hSA : S ⊆ A := sdiff_subset.trans (hLR ▸ subset_union_left)
  have hTA : T ⊆ A := sdiff_subset.trans (hLR ▸ subset_union_right)
  have hIα : I ⊆ ({α} : Set Circle)ᶜ := fun _ h he => disjoint_left.mp hAI (he.symm ▸ hαA) h
  have hOα : O ⊆ ({α} : Set Circle)ᶜ := fun _ h he => disjoint_left.mp hAO (he.symm ▸ hαA) h
  have hBα : B ⊆ ({α} : Set Circle)ᶜ := fun _ h he => disjoint_left.mp hAB (he.symm ▸ hαA) h
  let A₁ := α.angleDiff '' S
  let I₁ := α.angleDiff '' I
  let B₁ := α.angleDiff '' B
  let O₁ := α.angleDiff '' O
  let A₂ := α.angleDiff '' T
  have hcon {U : Set Circle} (hU : IsConnected U) (hUα : U ⊆ ({α} : Set Circle)ᶜ) :
      IsConnected (α.angleDiff '' U) := hU.image _ ((continuousOn_angleDiff_off_base α).mono hUα)
  have hdis {U W : Set Circle} (hUW : Disjoint U W) :
      Disjoint (α.angleDiff '' U) (α.angleDiff '' W) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact disjoint_left.mp hUW hx ((circleCoordFrom α).injective he ▸ hy)
  have hcl {x : Circle} (hx : x ≠ α) {U : Set Circle} (hxU : x ∈ closure U) :
      α.angleDiff x ∈ closure (α.angleDiff '' U) := by
    exact mem_closure_image ((continuousOn_angleDiff_off_base α).continuousAt
      ((isClosed_singleton.isOpen_compl : IsOpen ({α} : Set Circle)ᶜ).mem_nhds hx)) hxU
  have hAi : IsConnected A₁ := hcon hS (sdiff_subset_compl _ _)
  have hBij : IsConnected B₁ := hcon hB' hBα
  have hAii : IsConnected A₂ := hcon hT (sdiff_subset_compl _ _)
  have hIi : IsConnected I₁ := hcon hI hIα
  have hOi : IsConnected O₁ := hcon hO hOα
  have haa : α.angleDiff a ∈ A₁ := mem_image_of_mem _ haS
  have hbb : α.angleDiff b ∈ A₂ := mem_image_of_mem _ hbT
  have hcc : α.angleDiff c ∈ B₁ := mem_image_of_mem _ hB.left_mem
  have hdd : α.angleDiff d ∈ B₁ := mem_image_of_mem _ hB.right_mem
  have hcI₁ : α.angleDiff c ∈ closure I₁ := hcl (hBα hB.left_mem) hcI
  have hdO₁ : α.angleDiff d ∈ closure O₁ := hcl (hBα hB.right_mem) hdO
  have hAI₁ : Touch A₁ I₁ := Or.inl ⟨_, haa, hcl hαa.symm haI⟩
  have hIB₁ : Touch I₁ B₁ := Or.inr ⟨_, hcc, hcI₁⟩
  have hBO₁ : Touch B₁ O₁ := Or.inl ⟨_, hdd, hdO₁⟩
  have hOA₂ : Touch O₁ A₂ := Or.inr ⟨_, hbb, hcl hαb.symm hbO⟩
  have hcdg {U W : Set ℝ} (h : Before U W) {x y : ℝ} (hx : x ∈ closure U)
      (hy : y ∈ closure W) : x ≤ y := by
    have hW : W ⊆ Ici x := by
      intro z hz
      exact closure_minimal (fun v hv => (h v hv z hz).le) isClosed_Iic hx
    exact closure_minimal hW isClosed_Ici hy
  have hcd : α.angleDiff c ≠ α.angleDiff d := by
    intro heq
    obtain ⟨e', he'₀, he'₁⟩ := hB
    have hzero : (0 : unitInterval) = 1 := e'.injective (Subtype.ext
      (he'₀.trans (((circleCoordFrom α).injective heq).trans he'₁.symm)))
    exact zero_ne_one hzero
  refine ⟨α, hαA, hαa, hαb, ?_⟩
  rcases before_or_reverse hAi hIi (hdis (hAI.mono_left hSA)) with h | h
  · have hIB := continue_bank_order hAi hIi hBij (hdis (hAB.mono_left hSA)) (hdis hBI.symm) hAI₁ hIB₁ h
    have hBO := continue_bank_order hIi hBij hOi (hdis hIO) (hdis hBO) hIB₁ hBO₁ hIB
    have hOT := continue_bank_order hBij hOi hAii (hdis (hAB.mono_left hTA).symm)
      (hdis (hAO.mono_left hTA).symm) hBO₁ hOA₂ hBO
    exact Or.inl ⟨fun x hx => ⟨h _ haa _ (mem_image_of_mem _ hx), hIB _ (mem_image_of_mem _ hx) _ hcc⟩,
      fun z hz => ⟨hBO _ hdd _ (mem_image_of_mem _ hz), hOT _ (mem_image_of_mem _ hz) _ hbb⟩,
      fun x hx z hz => (hIB _ (mem_image_of_mem _ hx) _ hcc).trans (hBO _ hcc _ (mem_image_of_mem _ hz)),
      lt_of_le_of_ne (hcdg (fun x hx z hz => (hIB x hx _ hcc).trans (hBO _ hcc z hz)) hcI₁ hdO₁) hcd⟩
  · have hflip {U W : Set ℝ} (ht : Touch U W) : Touch W U := ht.elim Or.inr Or.inl
    have hrev {U W Q : Set ℝ} (hu : IsConnected U) (hw : IsConnected W) (hq : IsConnected Q)
        (huq : Disjoint U Q) (hwq : Disjoint W Q) (huw : Touch U W) (hwqt : Touch W Q)
        (hh : Before W U) : Before Q W := by
      rcases before_or_reverse hw hq hwq with he | he
      · rcases before_or_reverse hu hq huq with e' | e'
        · exact (not_touch_of_between hu.1 hh e' hwqt).elim
        · exact (not_touch_of_between hq.1 he e' (hflip huw)).elim
      · exact he
    have hBI := hrev hAi hIi hBij (hdis (hAB.mono_left hSA)) (hdis hBI.symm) hAI₁ hIB₁ h
    have hOB := hrev hIi hBij hOi (hdis hIO) (hdis hBO) hIB₁ hBO₁ hBI
    have hTO := hrev hBij hOi hAii (hdis (hAB.mono_left hTA).symm)
      (hdis (hAO.mono_left hTA).symm) hBO₁ hOA₂ hOB
    exact Or.inr ⟨fun x hx => ⟨hBI _ hcc _ (mem_image_of_mem _ hx), h _ (mem_image_of_mem _ hx) _ haa⟩,
      fun z hz => ⟨hTO _ hbb _ (mem_image_of_mem _ hz), hOB _ (mem_image_of_mem _ hz) _ hdd⟩,
      fun x hx z hz => (hOB _ (mem_image_of_mem _ hz) _ hcc).trans (hBI _ hcc _ (mem_image_of_mem _ hx)),
      lt_of_le_of_ne (hcdg (fun z hz x hx => (hOB z hz _ hcc).trans (hBI _ hcc x hx)) hdO₁ hcI₁) hcd.symm⟩

/-- The boundary chart carries a slit bank with its endpoints to the circle. -/
theorem cuff_chart_preimage_line {Y : Type} [TopologicalSpace Y] {P A : Set Y}
    (φ : Circle ≃ₜ P) (hAP : A ⊆ P) {a b : Y} (hA : IsLineWithEnds A a b) :
    IsLineWithEnds ((Subtype.val ∘ φ) ⁻¹' A)
      (φ.symm ⟨a, hAP hA.left_mem⟩) (φ.symm ⟨b, hAP hA.right_mem⟩) := by
  have h := GM07.image_of_isLineWithEnds φ.symm.isEmbedding
    (GM12.isLineWithEnds_subtype_preimage hAP
      (v := ⟨a, hAP hA.left_mem⟩) (w := ⟨b, hAP hA.right_mem⟩) hA)
  rw [φ.image_symm] at h
  exact h

/-- A cuff chart identifies closure points of a bank that lies in the cuff. -/
theorem cuff_chart_preimage_closure {Y : Type} [TopologicalSpace Y] {P A : Set Y}
    (φ : Circle ≃ₜ P) (hAP : A ⊆ P) :
    closure ((Subtype.val ∘ φ) ⁻¹' A) = (Subtype.val ∘ φ) ⁻¹' closure A := by
  let f : Circle → Y := Subtype.val ∘ φ
  have hf : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.comp φ.isEmbedding
  have hrange : range f = P := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact (φ z).2
    · intro hy
      exact ⟨φ.symm ⟨y, hy⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨y, hy⟩)⟩
  change closure (f ⁻¹' A) = f ⁻¹' closure A
  rw [hf.closure_eq_preimage_closure_image, image_preimage_eq_of_subset (hrange.symm ▸ hAP)]

/-- Reversing both bank orders gives the same two crossing tests. -/
theorem ordered_bank_crosses_reverse {V T : Type} [TopologicalSpace T]
    {ν : V → Set T} (hsingle : ∀ {v x y}, x ∈ ν v → y ∈ ν v → x = y)
    {Ω : CyclicPerm V} {C : Set T} {φ : Circle ≃ₜ C} (hag : SetAgreesWithOArcHomeo ν Ω C φ)
    {p q : ℕ} (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (hs : ∀ i, s i ∈ Ω.bar) (hr : ∀ i, r i ∈ Ω.bar)
    {a : Circle} (x : Fin (p + 1) → Circle) (y : Fin (q + 1) → Circle)
    (hx : ∀ i, (φ (x i)).1 ∈ ν (s i)) (hy : ∀ i, (φ (y i)).1 ∈ ν (r i))
    (hxx : StrictAnti fun i => a.angleDiff (x i)) (hyy : StrictMono fun i => a.angleDiff (y i))
    (hxy : (∀ i j, a.angleDiff (x i) < a.angleDiff (y j)) ∨
      (∀ i j, a.angleDiff (y j) < a.angleDiff (x i))) :
    (∀ {i j u v}, i < j → v < u → Ω.Crosses (r i) (s u) (r j) (s v)) ∧
    ∀ {i u v w}, u < v → v < w → Ω.Crosses (s u) (s w) (r i) (s v) := by
  have hxy' : (∀ (i : Fin (p + 1)) (j : Fin (q + 1)), a.angleDiff (x i.rev) < a.angleDiff (y j.rev)) ∨
      (∀ (i : Fin (p + 1)) (j : Fin (q + 1)), a.angleDiff (y j.rev) < a.angleDiff (x i.rev)) :=
    hxy.imp (fun h i j => h i.rev j.rev) (fun h i j => h i.rev j.rev)
  obtain ⟨h₁, h₂⟩ := ordered_bank_crosses hsingle hag (s ∘ Fin.rev) (r ∘ Fin.rev)
    (fun i => hs i.rev) (fun i => hr i.rev) (x ∘ Fin.rev) (y ∘ Fin.rev)
    (fun i => hx i.rev) (fun i => hy i.rev)
    (fun _ _ h => hxx (Fin.rev_lt_rev.mpr h)) (fun _ _ h => hyy (Fin.rev_lt_rev.mpr h)) hxy'
  refine ⟨?_, ?_⟩
  · intro i j u v hij hvu
    simpa only [Function.comp_apply, Fin.rev_rev] using
      (h₁ (Fin.rev_lt_rev.mpr hij) (Fin.rev_lt_rev.mpr hvu)).symm
  · intro i u v w huv hvw
    simpa only [Function.comp_apply, Fin.rev_rev] using
      (h₂ (i := i.rev) (Fin.rev_lt_rev.mpr hvw) (Fin.rev_lt_rev.mpr huv)).swap_left

/-- The disc drawing of the pinched shell and its added slit edge, with
both lifts of each slit endpoint and the original shell incidences. -/
structure OpenedPinchedAnnulus {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y]
    (M : Drawing T) (D R : Set T) (x : T) where
  surface : IsSurface Y
  disc : IsClosedDisc (univ : Set Y)
  projection : Y → T
  continuous_projection : Continuous projection
  outerCap : Set T
  outerEnd : T
  disc_outerCap : IsClosedDisc outerCap
  disjoint_caps : Disjoint D outerCap
  outerId : discBd R ≃ₜ discBd outerCap
  outerId_fixed : ∀ z : discBd R, z.1 ∈ M.V → z.1 ≠ x → (outerId z).1 = z.1
  outerId_contact : ∀ hx : x ∈ discBd R, (outerId ⟨x, hx⟩).1 = outerEnd
  outerVertices : discBd outerCap ∩ M.V = (discBd R ∩ M.V) \ {x}
  slit : Set T
  line_slit : IsLineWithEnds slit x outerEnd
  slit_inter_inner : slit ∩ D = {x}
  slit_inter_outer : slit ∩ outerCap = {outerEnd}
  original : Drawing Y
  drawing : Drawing Y
  vertexSet_original : original.V = projection ⁻¹' M.V
  firstOld : Y
  firstNew : Y
  lastOld : Y
  omittedNew : Y
  firstBank : Set Y
  lastBank : Set Y
  line_firstBank : IsLineWithEnds firstBank firstOld firstNew
  line_lastBank : IsLineWithEnds lastBank lastOld omittedNew
  disjoint_banks : Disjoint firstBank lastBank
  slit_banks : firstBank ∪ lastBank = projection ⁻¹' slit
  firstOld_projection : projection firstOld = x
  lastOld_projection : projection lastOld = x
  firstNew_projection : projection firstNew = outerEnd
  omittedNew_projection : projection omittedNew = outerEnd
  contact_fiber : projection ⁻¹' {x} = {firstOld, lastOld}
  firstNew_fresh : firstNew ∉ original.V
  outerEnd_not_mem : outerEnd ∉ M.U
  vertexSet_drawing : drawing.V = insert firstNew original.V
  original_le : original.toGraph ≤ drawing.toGraph
  edgeSet_drawing : drawing.E = insert (firstBank \ {firstOld, firstNew}) original.E
  slit_incidence : drawing.toGraph.IsLink (firstBank \ {firstOld, firstNew}) firstOld firstNew
  bd_eq : bd Y = projection ⁻¹' (discBd D ∪ discBd outerCap ∪ slit)
  boundary_vertices : drawing.V ∩ bd Y = projection ⁻¹' (discBd D ∩ M.V) ∪
    projection ⁻¹' (discBd outerCap ∩ M.V) ∪ {firstNew}
  punctured_inner : (projection ⁻¹' (discBd D \ {x}) : Set Y) ≃ₜ (discBd D \ {x} : Set T)
  punctured_inner_projection : ∀ z, (punctured_inner z).1 = projection z.1
  punctured_outer : (projection ⁻¹' (discBd outerCap \ {outerEnd}) : Set Y) ≃ₜ
    (discBd outerCap \ {outerEnd} : Set T)
  punctured_outer_projection : ∀ z, (punctured_outer z).1 = projection z.1
  firstOld_closure : firstOld ∈ closure (projection ⁻¹' (discBd D \ {x}))
  lastOld_closure : lastOld ∈ closure (projection ⁻¹' (discBd D \ {x}))
  firstNew_closure : firstNew ∈ closure (projection ⁻¹' (discBd outerCap \ {outerEnd}))
  omittedNew_closure : omittedNew ∈ closure (projection ⁻¹' (discBd outerCap \ {outerEnd}))
  lift_vertex : ∀ v ∈ M.V, ∃ w ∈ original.V, projection w = v
  uniquely_lifted : ∀ a b : Y, a ≠ b → a ∈ original.V → projection a = projection b → projection a = x
  edgeEquiv : E(M.toGraph) ≃ E(original.toGraph)
  project_edge : ∀ e : E(M.toGraph), ∀ a b, original.toGraph.IsLink (edgeEquiv e).1 a b →
    M.toGraph.IsLink e.1 (projection a) (projection b)

/-- A one-contact annulus opens to a disc after adding a cap and a slit.
Only the selected exterior end is made a vertex in the opened drawing. -/
theorem exists_opened_pinched_annulus {T : Type} [TopologicalSpace T] [T2Space T]
    (hS : IsClosedSurface T) (hs : IsSphere T) (M : Drawing T) {D R : Set T}
    (hD : IsClosedDisc D) (hR : IsClosedDisc R) (hDR : D ⊆ R) {x : T}
    (hcontact : D ∩ discBd R = {x}) (hxD : x ∈ discBd D) (hxM : x ∈ M.V)
    (hDoff : Disjoint (discInt D) M.U) (hnD : M.IsNormal (discBd D))
    (hMR : M.U ⊆ R) (hnR : M.IsNormal (discBd R)) :
    ∃ (Y : Type) (tY : TopologicalSpace Y), Nonempty (@OpenedPinchedAnnulus T Y _ tY M D R x) := by
  obtain ⟨K, L, y, g, hK, hDK, hKoff, hnK, hL, hyK, hyU, hLD, hLK, hLM, hgx, hg, hVouter⟩ :=
    exists_annular_caps_of_one_contact hS hs M (P := discBd R ∩ M.V) hR hDR hcontact hxM hMR hnR
      (hP := M.finite_V.inter_of_right _) (hPR := inter_subset_left)
  obtain ⟨Y, tY, f, H, hY, hdisc, hf, hHp, hHV, hbd, hsurj, hinj, _, ⟨eb, he⟩,
    ⟨A, B, hAB, hdis, hA, hB, hAf, hBf⟩, hhome, _⟩ :=
    open_annular_shell_drawing hS hs M hD hK hDK hDoff hKoff hnD hnK hL hxD hyK hLD hLK hLM
  let := tY
  have : T2Space Y := hY.2.1
  have hxy : x ≠ y := fun h => hyU (h ▸ M.V_subset_U hxM)
  have hAY : A ⊆ bd Y := fun z hz =>
    hbd.symm ▸ Or.inr (hAB ▸ Or.inl hz : z ∈ f ⁻¹' L)
  have hBY : B ⊆ bd Y := fun z hz =>
    hbd.symm ▸ Or.inr (hAB ▸ Or.inr hz : z ∈ f ⁻¹' L)
  obtain ⟨a, b, ha, hb, hax, hby, hAl, H', hH'V, hH'E, hHH', hab⟩ :=
    add_slit_edge_of_projection M H hf hHp hHV hA hAY hL hxy hAf hxM (hLM.trans inter_subset_right)
  obtain ⟨c, d, hc, _, hcx, hdy, hBl⟩ := lift_slit_line_with_ends hf hB hL hBf
  obtain ⟨eI, heI⟩ := hhome D x (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨eO, heO⟩ := hhome K y (Or.inr ⟨rfl, rfl⟩)
  let I := f ⁻¹' (discBd D \ {x})
  let O := f ⁻¹' (discBd K \ {y})
  have hparts : bd Y \ (A ∪ B) = I ∪ O := by
    rw [hAB, hbd]
    ext z
    change (f z ∈ (discBd D ∪ discBd K ∪ L) ∧ f z ∉ L) ↔ f z ∈ (discBd D \ {x}) ∪ (discBd K \ {y})
    constructor
    · rintro ⟨(hz | hz) | hz, hn⟩
      · exact Or.inl ⟨hz, fun h => hn (h.symm ▸ hL.left_mem)⟩
      · exact Or.inr ⟨hz, fun h => hn (h.symm ▸ hL.right_mem)⟩
      · exact (hn hz).elim
    · rintro (⟨hz, hn⟩ | ⟨hz, hn⟩)
      · exact ⟨Or.inl (Or.inl hz), fun hl => hn (hLD ▸ ⟨hl, discBd_subset D hz⟩)⟩
      · exact ⟨Or.inl (Or.inr hz), fun hl => hn (hLK ▸ ⟨hl, discBd_subset K hz⟩)⟩
  have hP' : IsOArc (bd Y) := by
    have heq : discBd (univ : Set Y) = bd Y := by
      ext z
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact (mem_bd_sub isOpen_univ).mp hv
      · intro hz
        exact ⟨⟨z, mem_univ _⟩, (mem_bd_sub isOpen_univ).mpr hz, rfl⟩
    exact heq ▸ hdisc.isOArc_discBd
  have hxK : x ∉ discBd K := fun h => disjoint_left.mp hDK (discBd_subset D hxD) (discBd_subset K h)
  have hyD : y ∉ discBd D := fun h => disjoint_left.mp hDK (discBd_subset D h) (discBd_subset K hyK)
  have hI : MapsTo f I (discBd D) := fun _ hz => hz.1
  have hO : MapsTo f O (discBd K) := fun _ hz => hz.1
  have haI : a ∈ closure I := slit_end_mem_cuff_closure hf hP' hAl hAY hBl.isCompact.isClosed
    hdis hparts hK.isOArc_discBd.isCompact.isClosed hO (hax.symm ▸ hxK)
  have hbO : b ∈ closure O := slit_end_mem_cuff_closure hf hP' hAl.symm hAY hBl.isCompact.isClosed
    hdis (hparts.trans (union_comm I O)) hD.isOArc_discBd.isCompact.isClosed hI (hby.symm ▸ hyD)
  have hcI : c ∈ closure I := slit_end_mem_cuff_closure hf hP' hBl hBY hAl.isCompact.isClosed
    hdis.symm ((congrArg (fun Z => bd Y \ Z) (union_comm B A)).trans hparts)
    hK.isOArc_discBd.isCompact.isClosed hO (hcx.symm ▸ hxK)
  have hdO : d ∈ closure O := slit_end_mem_cuff_closure hf hP' hBl.symm hBY hAl.isCompact.isClosed
    hdis.symm ((congrArg (fun Z => bd Y \ Z) (union_comm B A)).trans (hparts.trans (union_comm I O)))
    hD.isOArc_discBd.isCompact.isClosed hI (hdy.symm ▸ hyD)
  have hfiber : f ⁻¹' {x} = {a, c} := by
    ext z
    constructor
    · intro hz
      have hzx : f z = x := hz
      have hzL : f z ∈ L := hzx.symm ▸ hL.left_mem
      rcases (hAB.symm ▸ (show z ∈ f ⁻¹' L from hzL) : z ∈ A ∪ B) with h | h
      · exact Or.inl (hAf.injOn h ha (hzx.trans hax.symm))
      · exact Or.inr (hBf.injOn h hc (hzx.trans hcx.symm))
    · rintro (rfl | rfl)
      · exact hax
      · exact hcx
  have hfresh : b ∉ H.V := fun hb' => hyU (hby ▸ M.V_subset_U (hHV ▸ hb' : b ∈ f ⁻¹' M.V))
  exact ⟨Y, tY, ⟨{
    surface := hY
    disc := hdisc
    projection := f
    continuous_projection := hf
    outerCap := K
    outerEnd := y
    disc_outerCap := hK
    disjoint_caps := hDK
    outerId := g
    outerId_fixed := fun z hz => hg z ⟨z.2, hz⟩
    outerId_contact := fun _ => hgx
    outerVertices := hVouter Subset.rfl
    slit := L
    line_slit := hL
    slit_inter_inner := hLD
    slit_inter_outer := hLK
    original := H
    drawing := H'
    vertexSet_original := hHV
    firstOld := a
    firstNew := b
    lastOld := c
    omittedNew := d
    firstBank := A
    lastBank := B
    line_firstBank := hAl
    line_lastBank := hBl
    disjoint_banks := hdis
    slit_banks := hAB
    firstOld_projection := hax
    lastOld_projection := hcx
    firstNew_projection := hby
    omittedNew_projection := hdy
    contact_fiber := hfiber
    firstNew_fresh := hfresh
    outerEnd_not_mem := hyU
    vertexSet_drawing := hH'V
    original_le := hHH'
    edgeSet_drawing := hH'E
    slit_incidence := hab
    bd_eq := hbd
    boundary_vertices := slit_augmented_boundary_vertices M H H' hHV hH'V (hAY hb) hbd hxD
      (hLM.trans inter_subset_right)
    punctured_inner := eI
    punctured_inner_projection := heI
    punctured_outer := eO
    punctured_outer_projection := heO
    firstOld_closure := haI
    lastOld_closure := hcI
    firstNew_closure := hbO
    omittedNew_closure := hdO
    lift_vertex := hsurj
    uniquely_lifted := hinj
    edgeEquiv := eb
    project_edge := he }⟩⟩

/-- The four endpoints of an opened annular shell are the extreme
points of its two bank orders in any cuff chart, with a common choice
of increasing and decreasing directions. -/
theorem opened_annular_extreme_angles {T Y : Type} [TopologicalSpace T] [T2Space T]
    [TopologicalSpace Y] {D K L : Set T} {x y : T} (π : Y → T)
    (hD : IsClosedDisc D) (hK : IsClosedDisc K) (hDK : Disjoint D K)
    (hLD : L ∩ D = {x}) (hLK : L ∩ K = {y})
    {A B : Set Y} {a₀ b₀ c₀ d₀ : Y}
    (haLine : IsLineWithEnds A a₀ b₀) (hbLine : IsLineWithEnds B c₀ d₀)
    (hdis : Disjoint A B) (hAB : A ∪ B = π ⁻¹' L)
    (hbd : bd Y = π ⁻¹' (discBd D ∪ discBd K ∪ L))
    (eI : (π ⁻¹' (discBd D \ {x}) : Set Y) ≃ₜ (discBd D \ {x} : Set T))
    (eO : (π ⁻¹' (discBd K \ {y}) : Set Y) ≃ₜ (discBd K \ {y} : Set T))
    (haI : a₀ ∈ closure (π ⁻¹' (discBd D \ {x})))
    (hcI : c₀ ∈ closure (π ⁻¹' (discBd D \ {x})))
    (hbO : b₀ ∈ closure (π ⁻¹' (discBd K \ {y})))
    (hdO : d₀ ∈ closure (π ⁻¹' (discBd K \ {y})))
    (φ : Circle ≃ₜ bd Y) :
    let v : Circle → Y := Subtype.val ∘ φ
    let I := v ⁻¹' (π ⁻¹' (discBd D \ {x}))
    let O := v ⁻¹' (π ⁻¹' (discBd K \ {y}))
    ∃ a b c d : Circle, v a = a₀ ∧ v b = b₀ ∧ v c = c₀ ∧ v d = d₀ ∧
      ∃ α : Circle, v α ∈ A ∧ α ≠ a ∧ α ≠ b ∧
        (((∀ u ∈ I, α.angleDiff a < α.angleDiff u ∧ α.angleDiff u < α.angleDiff c) ∧
          (∀ w ∈ O, α.angleDiff d < α.angleDiff w ∧ α.angleDiff w < α.angleDiff b) ∧
          (∀ u ∈ I, ∀ w ∈ O, α.angleDiff u < α.angleDiff w) ∧ α.angleDiff c < α.angleDiff d) ∨
         ((∀ u ∈ I, α.angleDiff c < α.angleDiff u ∧ α.angleDiff u < α.angleDiff a) ∧
          (∀ w ∈ O, α.angleDiff b < α.angleDiff w ∧ α.angleDiff w < α.angleDiff d) ∧
          (∀ u ∈ I, ∀ w ∈ O, α.angleDiff w < α.angleDiff u) ∧ α.angleDiff d < α.angleDiff c)) := by
  dsimp only
  let f : Circle → Y := Subtype.val ∘ φ
  let I := π ⁻¹' (discBd D \ {x})
  let O := π ⁻¹' (discBd K \ {y})
  have haY : A ⊆ bd Y := fun z hz =>
    hbd.symm ▸ Or.inr (hAB ▸ Or.inl hz : z ∈ π ⁻¹' L)
  have hbY : B ⊆ bd Y := fun z hz =>
    hbd.symm ▸ Or.inr (hAB ▸ Or.inr hz : z ∈ π ⁻¹' L)
  have hiY : I ⊆ bd Y := fun _ hz => hbd.symm ▸ Or.inl (Or.inl hz.1)
  have hoY : O ⊆ bd Y := fun _ hz => hbd.symm ▸ Or.inl (Or.inr hz.1)
  let a := φ.symm ⟨a₀, haY haLine.left_mem⟩
  let b := φ.symm ⟨b₀, haY haLine.right_mem⟩
  let c := φ.symm ⟨c₀, hbY hbLine.left_mem⟩
  let d := φ.symm ⟨d₀, hbY hbLine.right_mem⟩
  have pa : f a = a₀ := congrArg Subtype.val (φ.apply_symm_apply _)
  have pb : f b = b₀ := congrArg Subtype.val (φ.apply_symm_apply _)
  have pc : f c = c₀ := congrArg Subtype.val (φ.apply_symm_apply _)
  have pd : f d = d₀ := congrArg Subtype.val (φ.apply_symm_apply _)
  have hconn {U : Set Y} (hU : U ⊆ bd Y) {Q : Set T} (e : U ≃ₜ Q)
      (hQ : IsPreconnected Q) (hUn : U.Nonempty) : IsConnected (f ⁻¹' U) := by
    obtain ⟨u, hu⟩ := hUn
    have : ConnectedSpace Q := isConnected_iff_connectedSpace.mp
      ⟨⟨(e ⟨u, hu⟩).1, (e ⟨u, hu⟩).2⟩, hQ⟩
    have hr : range f = bd Y := by
      refine subset_antisymm (by rintro _ ⟨z, rfl⟩; exact (φ z).2) ?_
      intro z hz
      exact ⟨φ.symm ⟨z, hz⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨z, hz⟩)⟩
    have hf : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.comp φ.isEmbedding
    exact isConnected_iff_connectedSpace.mpr
      (((hf.homeomorphOfSubsetRange (hr.symm ▸ hU)).trans e).connectedSpace_iff.mpr inferInstance)
  have dis_i : Disjoint (A ∪ B) I := by
    refine disjoint_left.mpr fun z hz hi => hi.2 ?_
    exact hLD ▸ ⟨(hAB ▸ hz : z ∈ π ⁻¹' L), discBd_subset _ hi.1⟩
  have dis_o : Disjoint (A ∪ B) O := by
    refine disjoint_left.mpr fun z hz ho => ho.2 ?_
    exact hLK ▸ ⟨(hAB ▸ hz : z ∈ π ⁻¹' L), discBd_subset _ ho.1⟩
  have dis_io : Disjoint I O := disjoint_left.mpr fun _ hi ho =>
    disjoint_left.mp hDK (discBd_subset _ hi.1) (discBd_subset _ ho.1)
  exact ⟨a, b, c, d, pa, pb, pc, pd, slit_bank_extreme_angles
    (cuff_chart_preimage_line φ haY haLine) (cuff_chart_preimage_line φ hbY hbLine)
    (hconn hiY eI (GM08.isPreconnected_oArc_sdiff_singleton hD.isOArc_discBd x)
      (closure_nonempty_iff.mp ⟨_, haI⟩))
    (hconn hoY eO (GM08.isPreconnected_oArc_sdiff_singleton hK.isOArc_discBd _)
      (closure_nonempty_iff.mp ⟨_, hbO⟩))
    ((dis_i.mono_left subset_union_left).preimage f) ((dis_o.mono_left subset_union_left).preimage f)
    (hdis.preimage f) ((dis_i.mono_left subset_union_right).preimage f)
    ((dis_o.mono_left subset_union_right).preimage f) (dis_io.preimage f)
    ((cuff_chart_preimage_closure φ hiY).symm ▸ (pa.symm ▸ haI : f a ∈ closure I))
    ((cuff_chart_preimage_closure φ hiY).symm ▸ (pc.symm ▸ hcI : f c ∈ closure I))
    ((cuff_chart_preimage_closure φ hoY).symm ▸ (pb.symm ▸ hbO : f b ∈ closure O))
    ((cuff_chart_preimage_closure φ hoY).symm ▸ (pd.symm ▸ hdO : f d ∈ closure O))⟩

/-- Extreme bank angles for an opened pinched shell. -/
theorem OpenedPinchedAnnulus.extreme_angles {T Y : Type} [TopologicalSpace T] [T2Space T]
    [TopologicalSpace Y] {M : Drawing T} {D R : Set T} {x : T}
    (W : OpenedPinchedAnnulus M D R x) (hD : IsClosedDisc D) (φ : Circle ≃ₜ bd Y) :
    let v : Circle → Y := Subtype.val ∘ φ
    let I := v ⁻¹' (W.projection ⁻¹' (discBd D \ {x}))
    let O := v ⁻¹' (W.projection ⁻¹' (discBd W.outerCap \ {W.outerEnd}))
    ∃ a b c d : Circle, v a = W.firstOld ∧ v b = W.firstNew ∧ v c = W.lastOld ∧ v d = W.omittedNew ∧
      ∃ α : Circle, v α ∈ W.firstBank ∧ α ≠ a ∧ α ≠ b ∧
        (((∀ u ∈ I, α.angleDiff a < α.angleDiff u ∧ α.angleDiff u < α.angleDiff c) ∧
          (∀ w ∈ O, α.angleDiff d < α.angleDiff w ∧ α.angleDiff w < α.angleDiff b) ∧
          (∀ u ∈ I, ∀ w ∈ O, α.angleDiff u < α.angleDiff w) ∧ α.angleDiff c < α.angleDiff d) ∨
         ((∀ u ∈ I, α.angleDiff c < α.angleDiff u ∧ α.angleDiff u < α.angleDiff a) ∧
          (∀ w ∈ O, α.angleDiff b < α.angleDiff w ∧ α.angleDiff w < α.angleDiff d) ∧
          (∀ u ∈ I, ∀ w ∈ O, α.angleDiff w < α.angleDiff u) ∧ α.angleDiff d < α.angleDiff c)) := by
  exact opened_annular_extreme_angles W.projection hD W.disc_outerCap W.disjoint_caps
    W.slit_inter_inner W.slit_inter_outer W.line_firstBank W.line_lastBank W.disjoint_banks
    W.slit_banks W.bd_eq W.punctured_inner W.punctured_outer W.firstOld_closure W.lastOld_closure
    W.firstNew_closure W.omittedNew_closure φ

private theorem strictMono_cons_bank {A B : Type} [Preorder B] {m : ℕ} (f : A → B)
    (x : A) (s : Fin m → A) (h : StrictMono (f ∘ s)) (hx : ∀ i, f x < f (s i)) :
    StrictMono (f ∘ Fin.cons x s) := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact fun h => (lt_irrefl _ h).elim
  · exact fun _ => hx _
  · exact fun h => (Fin.not_lt_zero _ h).elim
  · exact fun h' => h (Fin.succ_lt_succ_iff.mp h')

private theorem strictMono_snoc_bank {A B : Type} [Preorder B] {m : ℕ} (f : A → B)
    (s : Fin m → A) (x : A) (h : StrictMono (f ∘ s)) (hx : ∀ i, f (s i) < f x) :
    StrictMono (f ∘ Fin.snoc s x) := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · exact fun h => (lt_irrefl _ h).elim
  · exact fun h => ((Fin.le_last _).not_gt h).elim
  · exact fun _ => by simpa [Function.comp_apply] using hx _
  · exact fun h' => by simpa [Function.comp_apply] using h (Fin.castSucc_lt_castSucc_iff.mp h')

private theorem can_orient_bank {A : Type} [Preorder A] {m : ℕ} (f : Fin m → A)
    (h : StrictMono f ∨ StrictAnti f) :
    (∃ τ : Fin m → Fin m, (τ = id ∨ τ = Fin.rev) ∧ StrictMono (f ∘ τ)) ∧
    ∃ τ : Fin m → Fin m, (τ = id ∨ τ = Fin.rev) ∧ StrictAnti (f ∘ τ) := by
  have hrev : StrictAnti (Fin.rev : Fin m → Fin m) := fun _ _ h => Fin.rev_lt_rev.mpr h
  rcases h with h | h
  · exact ⟨⟨id, Or.inl rfl, h⟩, Fin.rev, Or.inr rfl, h.comp_strictAnti hrev⟩
  · exact ⟨⟨Fin.rev, Or.inr rfl, h.comp hrev⟩, id, Or.inl rfl, h⟩

private theorem split_banks_angles {A B : Type} [Preorder B] {m n : ℕ} (f : A → B)
    (a b c d : A) (s : Fin m → A) (r : Fin n → A)
    (hs : StrictMono (f ∘ s)) (hr : StrictAnti (f ∘ r))
    (hsa : ∀ i, f a < f (s i)) (hsc : ∀ i, f (s i) < f c)
    (hrd : ∀ j, f d < f (r j)) (hrb : ∀ j, f (r j) < f b)
    (hac : f a < f c) (hdb : f d < f b) (hcd : f c < f d) :
    let S : Fin (m + 2) → A := Fin.cons a (Fin.snoc s c)
    let R : Fin (n + 1) → A := Fin.cons b r
    StrictMono (f ∘ S) ∧ StrictAnti (f ∘ R) ∧ ∀ i j, f (S i) < f (R j) := by
  let S : Fin (m + 2) → A := Fin.cons a (Fin.snoc s c)
  let R : Fin (n + 1) → A := Fin.cons b r
  have hmono : StrictMono (f ∘ S) := strictMono_cons_bank f _ _ (strictMono_snoc_bank f s c hs hsc)
    (fun i => Fin.lastCases (by simpa using hac) (fun j => by simpa using hsa j) i)
  have hanti : StrictAnti (f ∘ R) := @strictMono_cons_bank A Bᵒᵈ _ _ f b r hr hrb
  refine ⟨hmono, hanti, fun i j => ?_⟩
  have hi : f (S i) ≤ f c := by
    have h := hmono.monotone (Fin.le_last i)
    simpa [S, Function.comp_apply] using h
  have hj : f d ≤ f (R j) := Fin.cases (by simpa [R] using hdb.le)
    (fun j => by simpa [R] using (hrd j).le) j
  exact hi.trans_lt (hcd.trans_le hj)

private theorem finite_punctured_angles {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y]
    {C : Set T} {F : Set Y} (φ : Circle ≃ₜ C) (ζ : Circle ≃ₜ F) (f : Y → T)
    (a b : Circle) (z : T) (hz : (φ a).1 = z)
    (e : (f ⁻¹' (C \ {z}) : Set Y) ≃ₜ (C \ {z} : Set T))
    (he : ∀ w, (e w).1 = f w.1) (hF : f ⁻¹' (C \ {z}) ⊆ F)
    (hb : f (ζ b).1 ∉ C \ {z}) {m : ℕ} (s t : Fin m → Circle)
    (hsa : ∀ i, s i ≠ a) (hst : ∀ i, f (ζ (t i)).1 = (φ (s i)).1)
    (hs : StrictMono (fun i => a.angleDiff (s i))) :
    StrictMono (fun i => b.angleDiff (t i)) ∨ StrictAnti (fun i => b.angleDiff (t i)) := by
  subst z
  rcases punctured_bank_order_under_projection φ ζ f a b e he hF hb with h | h
  · exact Or.inl fun i j hij => h (hsa i) (hsa j) (hst i) (hst j) (hs hij)
  · exact Or.inr fun i j hij => h (hsa i) (hsa j) (hst i) (hst j) (hs hij)

/-- Order the finite banks of the opened pinched shell using the two original
cuff charts. Only the interiors may reverse. The initial old endpoint and the
initial outer endpoint always remain on the same lifted slit. -/
theorem OpenedPinchedAnnulus.finite_bank_orders {T Y : Type} [TopologicalSpace T] [T2Space T]
    [TopologicalSpace Y] {M : Drawing T} {D R : Set T} {x : T}
    (W : OpenedPinchedAnnulus M D R x) (hD : IsClosedDisc D)
    (φ : Circle ≃ₜ discBd D) (ψ₀ : Circle ≃ₜ discBd R) (ζ : Circle ≃ₜ bd Y)
    {Ω : CyclicPerm Y} (hag : SetAgreesWithOArcHomeo (fun z : Y => {z}) Ω (bd Y) ζ)
    (hbar : Ω.bar = W.drawing.V ∩ bd Y) (hxM : x ∈ M.V)
    (a₀ b₀ : Circle) (ha₀ : (φ a₀).1 = x) (hb₀ : (ψ₀ b₀).1 = x)
    {m n : ℕ} (s : Fin m → Y) (r : Fin n → Y)
    (hs : ∀ i, s i ∈ Ω.bar) (hr : ∀ i, r i ∈ Ω.bar)
    (u : Fin m → Circle) (w : Fin n → Circle)
    (hua : ∀ i, u i ≠ a₀) (hwb : ∀ i, w i ≠ b₀)
    (hpu : ∀ i, W.projection (s i) = (φ (u i)).1)
    (hpw : ∀ i, W.projection (r i) = (ψ₀ (w i)).1)
    (hwM : ∀ i, (ψ₀ (w i)).1 ∈ M.V)
    (hu : StrictMono fun i => a₀.angleDiff (u i))
    (hw : StrictMono fun i => b₀.angleDiff (w i)) :
    ∃ (σ : Fin m → Fin m) (τ : Fin n → Fin n), (σ = id ∨ σ = Fin.rev) ∧ (τ = id ∨ τ = Fin.rev) ∧
      let S : Fin (m + 2) → Y := Fin.cons W.firstOld (Fin.snoc (s ∘ σ) W.lastOld)
      let R' : Fin (n + 1) → Y := Fin.cons W.firstNew (r ∘ τ)
      (∀ {i j v z}, i < j → z < v → Ω.Crosses (R' i) (S v) (R' j) (S z)) ∧
        ∀ {i u v w}, u < v → v < w → Ω.Crosses (S u) (S w) (R' i) (S v) := by
  let f := W.projection
  let I := f ⁻¹' (discBd D \ {x})
  let O := f ⁻¹' (discBd W.outerCap \ {W.outerEnd})
  let ψ := ψ₀.trans W.outerId
  have hψb : (ψ b₀).1 = W.outerEnd := by
    change (W.outerId (ψ₀ b₀)).1 = W.outerEnd
    have he : ψ₀ b₀ = ⟨x, hb₀ ▸ (ψ₀ b₀).2⟩ := Subtype.ext hb₀
    rw [he, W.outerId_contact]
  have hpw' (i : Fin n) : f (r i) = (ψ (w i)).1 := by
    refine (hpw i).trans (W.outerId_fixed _ (hwM i) ?_).symm
    intro h
    exact hwb i (ψ₀.injective (Subtype.ext (h.trans hb₀.symm)))
  have hiY : I ⊆ bd Y := fun _ hz => W.bd_eq.symm ▸ Or.inl (Or.inl hz.1)
  have hoY : O ⊆ bd Y := fun _ hz => W.bd_eq.symm ▸ Or.inl (Or.inr hz.1)
  let u' (i : Fin m) : Circle := ζ.symm ⟨s i, (hbar ▸ hs i).2⟩
  let w' (i : Fin n) : Circle := ζ.symm ⟨r i, (hbar ▸ hr i).2⟩
  have hu' (i) : (ζ (u' i)).1 = s i := congrArg Subtype.val (ζ.apply_symm_apply _)
  have hw' (i) : (ζ (w' i)).1 = r i := congrArg Subtype.val (ζ.apply_symm_apply _)
  have huI (i) : (ζ (u' i)).1 ∈ I := by
    change f (ζ (u' i)).1 ∈ discBd D \ {x}
    rw [hu', show f (s i) = (φ (u i)).1 from hpu i]
    exact ⟨(φ (u i)).2, fun he => hua i (φ.injective (Subtype.ext (he.trans ha₀.symm)))⟩
  have hwO (i) : (ζ (w' i)).1 ∈ O := by
    change f (ζ (w' i)).1 ∈ discBd W.outerCap \ {W.outerEnd}
    rw [hw', hpw']
    exact ⟨(ψ (w i)).2, fun he => hwb i (ψ.injective (Subtype.ext (he.trans hψb.symm)))⟩
  obtain ⟨a, b, c, d, pa₀, pb₀, pc₀, _, α, hα, _, _, h_extreme⟩ := W.extreme_angles hD ζ
  have pa : (ζ a).1 = W.firstOld := pa₀
  have pb : (ζ b).1 = W.firstNew := pb₀
  have pc : (ζ c).1 = W.lastOld := pc₀
  have hαL : f (ζ α).1 ∈ W.slit :=
    (W.slit_banks ▸ Or.inl hα : (ζ α).1 ∈ W.projection ⁻¹' W.slit)
  have hαI : f (ζ α).1 ∉ discBd D \ {x} := fun h => h.2
    (W.slit_inter_inner ▸ ⟨hαL, discBd_subset _ h.1⟩)
  have hαO : f (ζ α).1 ∉ discBd W.outerCap \ {W.outerEnd} := fun h => h.2
    (W.slit_inter_outer ▸ ⟨hαL, discBd_subset _ h.1⟩)
  have huA := finite_punctured_angles φ ζ f a₀ α x ha₀ W.punctured_inner
    W.punctured_inner_projection hiY hαI u u' hua
    (fun i => (congrArg f (hu' i)).trans (hpu i)) hu
  have hwA := finite_punctured_angles ψ ζ f b₀ α W.outerEnd hψb W.punctured_outer
    W.punctured_outer_projection hoY hαO w w' hwb
    (fun i => (congrArg f (hw' i)).trans (hpw' i)) hw
  have hI : ((Subtype.val ∘ ζ) ⁻¹' I : Set Circle).Nonempty := by
    have he : a ∈ closure ((Subtype.val ∘ ζ) ⁻¹' I) := by
      rw [cuff_chart_preimage_closure ζ hiY]
      change (ζ a).1 ∈ closure I
      exact pa.symm ▸ W.firstOld_closure
    exact closure_nonempty_iff.mp ⟨a, he⟩
  have hO : ((Subtype.val ∘ ζ) ⁻¹' O : Set Circle).Nonempty := by
    have he : b ∈ closure ((Subtype.val ∘ ζ) ⁻¹' O) := by
      rw [cuff_chart_preimage_closure ζ hoY]
      change (ζ b).1 ∈ closure O
      exact pb.symm ▸ W.firstNew_closure
    exact closure_nonempty_iff.mp ⟨b, he⟩
  have haΩ : W.firstOld ∈ Ω.bar := by
    rw [hbar]
    refine ⟨W.vertexSet_drawing.symm ▸ mem_insert_of_mem _ ?_, pa ▸ (ζ a).2⟩
    rw [W.vertexSet_original]
    change W.projection W.firstOld ∈ M.V
    rwa [W.firstOld_projection]
  have hbΩ : W.firstNew ∈ Ω.bar := hbar.symm ▸
    ⟨W.vertexSet_drawing.symm ▸ Or.inl rfl, pb ▸ (ζ b).2⟩
  have hcΩ : W.lastOld ∈ Ω.bar := by
    rw [hbar]
    refine ⟨W.vertexSet_drawing.symm ▸ mem_insert_of_mem _ ?_, pc ▸ (ζ c).2⟩
    rw [W.vertexSet_original]
    change W.projection W.lastOld ∈ M.V
    rwa [W.lastOld_projection]
  have hsingle : ∀ {v u w : Y}, u ∈ ({v} : Set Y) → w ∈ ({v} : Set Y) → u = w :=
    fun hu hw => (mem_singleton_iff.mp hu).trans (mem_singleton_iff.mp hw).symm
  have hSB (σ : Fin m → Fin m) (i : Fin (m + 2)) :
      (Fin.cons W.firstOld (Fin.snoc (s ∘ σ) W.lastOld) : Fin (m + 2) → Y) i ∈ Ω.bar := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using haΩ
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hcΩ
      · simpa [Function.comp_apply] using hs (σ j)
  have hRB (τ : Fin n → Fin n) (i : Fin (n + 1)) :
      (Fin.cons W.firstNew (r ∘ τ) : Fin (n + 1) → Y) i ∈ Ω.bar := by
    exact Fin.cases (by simpa using hbΩ) (fun j => by simpa [Function.comp_apply] using hr (τ j)) i
  have hSζ (σ : Fin m → Fin m) (i : Fin (m + 2)) :
      (ζ ((Fin.cons a (Fin.snoc (u' ∘ σ) c) : Fin (m + 2) → Circle) i)).1 =
      (Fin.cons W.firstOld (Fin.snoc (s ∘ σ) W.lastOld) : Fin (m + 2) → Y) i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using pa
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using pc
      · simpa [Function.comp_apply] using hu' (σ j)
  have hRζ (τ : Fin n → Fin n) (i : Fin (n + 1)) :
      (ζ ((Fin.cons b (w' ∘ τ) : Fin (n + 1) → Circle) i)).1 =
      (Fin.cons W.firstNew (r ∘ τ) : Fin (n + 1) → Y) i := by
    exact Fin.cases (by simpa using pb) (fun j => by simpa [Function.comp_apply] using hw' (τ j)) i
  obtain ⟨i₀, hi₀⟩ := hI
  obtain ⟨j₀, hj₀⟩ := hO
  rcases h_extreme with ⟨hI', hO', _, hcd⟩ | ⟨hI', hO', _, hcd⟩
  · obtain ⟨σ, hσ, hσmono⟩ := (can_orient_bank _ huA).1
    obtain ⟨τ, hτ, hτanti⟩ := (can_orient_bank _ hwA).2
    have hac := (hI' i₀ hi₀).1.trans (hI' i₀ hi₀).2
    have hdb := (hO' j₀ hj₀).1.trans (hO' j₀ hj₀).2
    obtain ⟨hmono, hanti, hsep⟩ := split_banks_angles α.angleDiff a b c d (u' ∘ σ) (w' ∘ τ)
      hσmono hτanti (fun i => (hI' _ (huI _)).1) (fun i => (hI' _ (huI _)).2)
      (fun j => (hO' _ (hwO _)).1) (fun j => (hO' _ (hwO _)).2) hac hdb hcd
    exact ⟨σ, τ, hσ, hτ, ordered_bank_crosses hsingle hag _ _ (hSB σ) (hRB τ) _ _
      (fun i => mem_singleton_iff.mpr (hSζ σ i)) (fun i => mem_singleton_iff.mpr (hRζ τ i))
      hmono hanti (Or.inl hsep)⟩
  · obtain ⟨σ, hσ, hσanti⟩ := (can_orient_bank _ huA).2
    obtain ⟨τ, hτ, hτmono⟩ := (can_orient_bank _ hwA).1
    have hac := (hI' i₀ hi₀).1.trans (hI' i₀ hi₀).2
    have hdb := (hO' j₀ hj₀).1.trans (hO' j₀ hj₀).2
    obtain ⟨hanti, hmono, hsep⟩ := @split_banks_angles Circle ℝᵒᵈ _ m n α.angleDiff a b c d
      (u' ∘ σ) (w' ∘ τ) hσanti hτmono (fun i => (hI' _ (huI _)).2) (fun i => (hI' _ (huI _)).1)
      (fun j => (hO' _ (hwO _)).2) (fun j => (hO' _ (hwO _)).1) hac hdb hcd
    exact ⟨σ, τ, hσ, hτ, ordered_bank_crosses_reverse hsingle hag _ _ (hSB σ) (hRB τ) _ _
      (fun i => mem_singleton_iff.mpr (hSζ σ i)) (fun i => mem_singleton_iff.mpr (hRζ τ i))
      hanti hmono (Or.inr hsep)⟩

/-- The first position of the old bank has its own copy of the contact.
The last old position uses `none` and the outer contact uses `some (some _)`. -/
def pinchedOldFoot {V : Type} {p : ℕ} (s : Fin (p + 1) → V) (j : Fin (p + 1)) :
    Option (Option V) :=
  if j = 0 then some none else some (some (s j))

@[simp] theorem mergeFirstOldFoot_pinchedOldFoot {V : Type} {p : ℕ} (s : Fin (p + 1) → V)
    (j : Fin (p + 1)) : mergeFirstOldFoot (s 0) (pinchedOldFoot s j) = some (s j) := by
  by_cases hj : j = 0
  · subst j
    simp [pinchedOldFoot, mergeFirstOldFoot]
  · simp [pinchedOldFoot, mergeFirstOldFoot, hj]

/-- First identify the two contact copies joined by the added edge, and
then splice and close the slit by the usual two-copy construction. -/
theorem splice_annular_band_at_pinched_foot {V E : Type} {p q : ℕ} (hq : 0 < q)
    {G A B B₀ : Graph V E} (hA : A ≤ G) (hB : B ≤ G) (hB₀ : B₀ ≤ B)
    (hG : subgraphUnion G A B = G) (hV : V(B₀) = V(B)) (hfinite : V(G).Finite)
    (s : Fin (p + 1) → V) (r : Fin (q + 1) → V) (hs₀ : s 0 ∈ V(B₀)) (hr : range r ⊆ V(B₀))
    (hcommon : V(A) ∩ V(B) ⊆ range s)
    (hwrap : ∀ e ∈ E(B) \ E(B₀), ∀ v, B.Inc e v → v = r (Fin.last q) ∨ v = r 0)
    (a : BoundaryArcs V p) (ha : a.CoversEdges A) (has : ∀ i, i ∈ a.slots (s i))
    (b : Fin (q + 1) → Fin (p + 2)) (hb : Monotone b)
    (hLast : b (Fin.last q) = Fin.last (p + 1))
    (d : BoundaryArcs (Option (Option V)) q) {X : Set (Option (Option V))} (hX : X.Finite)
    (hXv : ∀ v ∈ V(B₀), some (some v) ∈ X) (hfirst : some none ∈ X) (hnone : none ∈ X)
    (hmeet : (d.slots (some none) ∩ d.slots (some (some (s 0)))).Nonempty)
    (hcover : ∀ e ∈ E(B₀), ∃ i, ∀ v, B₀.Inc e v →
      ∃ x : Option (Option V), (mergeFirstOldFoot (s 0) x).getD (s 0) = v ∧ i ∈ d.slots x)
    (hdr : ∀ i, i ∈ d.slots (some (some (r i))))
    (hdports : ∀ j : Fin (p + 1), ∀ i, j.castSucc ≤ b i →
      (∀ k < i, b k ≤ j.castSucc) → i ∈ d.slots (pinchedOldFoot s j))
    (hdend : Fin.last q ∈ d.slots none)
    (hdload : ∀ i, (d.traversers X i).ncard ≤ 2)
    (hdzero : d.traversers X (Fin.last q) = ∅) :
    ∃ c : BoundaryArcs V q, c.CoversEdges G ∧ (∀ i, i ∈ c.slots (r i)) ∧
      ∀ i, ∃ j : Fin (p + 1),
        (c.traversers V(G) i).ncard ≤ (a.traversers V(A) j).ncard + 2 := by
  let f := mergeFirstOldFoot (s 0)
  obtain ⟨d', hs, htr⟩ := merge_first_old_foot_arcs (s 0) d hfirst (hXv _ hs₀) hmeet
  refine splice_annular_band_at_split_foot hq hA hB hB₀ hG hV hfinite s r hs₀ hr
    hcommon hwrap a ha has b hb hLast d' (hX.image f) ?_
    ⟨none, hnone, rfl⟩ ?_ (fun i => hs _ (hdr i)) ?_ (hs _ hdend) ?_ ?_
  · exact fun v hv => ⟨some (some v), hXv v hv, rfl⟩
  · intro e he
    obtain ⟨i, hi⟩ := hcover e he
    refine ⟨i, fun v hv => ?_⟩
    obtain ⟨x, hfx, hx⟩ := hi v hv
    exact ⟨f x, hfx, hs x hx⟩
  · intro j i hj hk
    rw [← mergeFirstOldFoot_pinchedOldFoot s j]
    exact hs _ (hdports j i hj hk)
  · intro i
    have hfin : (d.traversers X i).Finite := hX.subset fun _ hv => hv.1
    exact (ncard_le_ncard (htr i) (hfin.image f)).trans ((ncard_image_le hfin).trans (hdload i))
  · have h := htr (Fin.last q)
    rw [hdzero, image_empty] at h
    exact subset_empty_iff.mp h

end Paper2.ExtKNTW18Nest
