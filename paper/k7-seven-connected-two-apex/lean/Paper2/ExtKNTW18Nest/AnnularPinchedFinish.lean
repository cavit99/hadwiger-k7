module

public import Paper2.ExtKNTW18Nest.AnnularCompatible
import Paper2.ExtKNTW18Nest.AnnularPinchedOrder
import Paper2.ExtKNTW18Nest.AnnularBankOrder
import Paper2.ExtKNTW18Nest.AnnularSplice
import GraphMinor.GM11.PerimeterPull

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}
variable {P : Presentation N} {s d : ℕ} {C : Fin s → Graph V E}
variable {R : Fin s → Set EuclideanPlane} {W : WeightedCut S U P C R d} {i : Fin s}

local notation "ι" => (OnePoint.some : EuclideanPlane → OnePoint EuclideanPlane)

/-- A single contact can be expanded to the ring. The fake slit edge
joins its first old and new copies, giving the common slot needed to
identify them before closing the remaining slit. -/
theorem weighted_cut_at_pinched_annulus (A : CompatibleAnnularShell W i) (hd : 1 ≤ d)
    {x : OnePoint EuclideanPlane} (hxD : x ∈ discBd (ι '' W.disc))
    (hxM : x ∈ A.drawing.drawing.V)
    (hcontact : (ι '' W.disc) ∩ discBd (ι '' R i) = {x}) :
    ∃ W' : WeightedCut S U P C R d, W'.disc = R i := by
  classical
  let M := A.drawing.drawing
  let ν (v : V) := ι (vertexPt P.Γ v)
  have hsphere : IsSphere (OnePoint EuclideanPlane) := ⟨Homeomorph.refl _⟩
  have hS := (GM11.IsSphere.isClosedSurface hsphere).1
  have hxR : x ∈ discBd (ι '' R i) := (hcontact.symm ▸ mem_singleton x :
    x ∈ (ι '' W.disc) ∩ discBd (ι '' R i)).2
  obtain ⟨Y, tY, ⟨J⟩⟩ := exists_opened_pinched_annulus hS hsphere M A.oldDisc A.newDisc
    (image_mono A.subdisc) hcontact hxD hxM A.oldOff A.oldNormal
    (A.drawing_U.symm ▸ image_mono (A.source_shell.trans sdiff_subset)) A.newNormal
  let := tY
  obtain ⟨T, hTG, hTbar, hTr, ζ, hζ⟩ := rural_society_of_opened_disc J.surface J.disc J.drawing
  have hTV : V(T.G) = J.drawing.V := congrArg Graph.vertexSet hTG
  obtain ⟨φ, z, hz, hφ, hφa⟩ := annular_bank_chart P.Γ W.closedDisc W.boundary W.agrees A.oldBd
  obtain ⟨ψ, w, hw, hψ, hψa⟩ := annular_bank_chart P.Γ (A.ringDisc i) A.ringOrder_Bd A.ring_agrees A.newBd
  let a := φ.symm ⟨x, hxD⟩
  let b := ψ.symm ⟨x, hxR⟩
  have ha : (φ a).1 = x := congrArg Subtype.val (φ.apply_symm_apply _)
  have hb : (ψ b).1 = x := congrArg Subtype.val (ψ.apply_symm_apply _)
  obtain ⟨u, hu, huX⟩ := A.old_marked ▸ (show x ∈ discBd (ι '' W.disc) ∩ M.V from ⟨hxD, hxM⟩)
  obtain ⟨v, hv, hvX⟩ := A.ring_marked ▸ (show x ∈ discBd (ι '' R i) ∩ M.V from ⟨hxR, hxM⟩)
  have huV : u ∈ V(A.shell) := A.old_bank_in_shell hu
  have hvV : v ∈ V(A.shell) := A.ring_vertices (A.ring_order_vertices ▸ hv)
  have hν : InjOn ν V(A.shell) := by
    intro j hj k hk h
    exact vertexPt_injOn P.Γ (A.shell_le_graph.vertexSet_mono hj) (A.shell_le_graph.vertexSet_mono hk)
      ((OnePoint.isOpenEmbedding_coe (X := EuclideanPlane)).injective h)
  have huv : u = v := hν huV hvV (huX.trans hvX.symm)
  obtain ⟨t, htI, htR, htC, htS, ht0⟩ := W.clockwise_bank_at_angle hφa a z hz hφ
  obtain ⟨q, r, hrI, hrR, hrC, hrS, hr0⟩ := clockwise_enumeration_from_angle
    (fun h h' => (mem_singleton_iff.mp h).trans (mem_singleton_iff.mp h').symm)
    hψa ⟨v, hv⟩ b w hw (fun k hk => mem_singleton_iff.mpr (hψ k hk))
  have htU := ht0 u hu (φ.injective (Subtype.ext ((hφ u hu).trans (huX.trans ha.symm))))
  have hrV := hr0 v hv (ψ.injective (Subtype.ext ((hψ v hv).trans (hvX.trans hb.symm))))
  have htA : z (t 0) = a := φ.injective (Subtype.ext ((hφ (t 0) (htR ▸ mem_range_self _)).trans
    ((htU ▸ huX : ν (t 0) = x).trans ha.symm)))
  have hrB : w (r 0) = b := ψ.injective (Subtype.ext ((hψ (r 0) (hrR ▸ mem_range_self _)).trans
    ((hrV ▸ hvX : ν (r 0) = x).trans hb.symm)))
  have htMarks := (annular_coordinate_range t htR (fun v => (φ (z v)).1) ν hφ).trans A.old_marked.symm
  have hrMarks := (annular_coordinate_range r hrR (fun v => (ψ (w v)).1) ν hψ).trans A.ring_marked.symm
  obtain ⟨ss, rr, oldReverse, outerReverse, hss, hrr, hsep, hbar, hss0, hssLast, hrr0,
    hprojectS, hprojectR, hcross₁, hcross₂⟩ := J.complete_bank_orders A.oldDisc φ ψ ζ hζ hTbar
      (z ∘ t) (w ∘ r) (by simpa only [Function.comp_apply, htA] using ha)
      (by simpa only [Function.comp_apply, hrB] using hb)
      (by simpa only [Function.comp_apply, htA] using htS)
      (by simpa only [Function.comp_apply, hrB] using hrS) htMarks hrMarks
  let t' (j : Fin (W.n + 1)) := t (if oldReverse then -j else j)
  let r' (j : Fin (q + 1)) := r (if outerReverse then -j else j)
  have ht'0 : t' 0 = u := by cases oldReverse <;> simpa [t'] using htU
  have hr'0 : r' 0 = u := by cases outerReverse <;> simpa [r', huv] using hrV
  have ht'R : range t' = W.Ω.bar := by
    cases oldReverse
    · exact htR
    · exact neg_surjective.range_comp t |>.trans htR
  have hr'R : range r' = A.ringOrder.bar := by
    cases outerReverse
    · exact hrR
    · exact neg_surjective.range_comp r |>.trans hrR
  have hr'I : Function.Injective r' := by
    cases outerReverse
    · exact hrI
    · exact hrI.comp neg_injective
  have ht'C : W.Ω.IsClockwiseSeq (List.ofFn t') ∨ W.Ω.IsClockwiseSeq (List.ofFn fun j => t' (-j)) := by
    cases oldReverse
    · exact Or.inl htC
    · exact Or.inr (by simpa [t'] using htC)
  have hr'C : A.ringOrder.IsClockwiseSeq (List.ofFn r') ∨
      A.ringOrder.IsClockwiseSeq (List.ofFn fun j => r' (-j)) := by
    cases outerReverse
    · exact Or.inl hrC
    · exact Or.inr (by simpa [r'] using hrC)
  obtain ⟨π, hπ, hπpt, hπE, hπLift⟩ := annular_open_graph_projection A.drawing J.original
    J.projection u ν A.drawing_points J.vertexSet_original J.lift_vertex J.edgeEquiv J.project_edge
  have hπB (y : Y) (hy : y ∈ J.original.V) : π y ∈ V(A.shell) := hπ ▸ mem_image_of_mem π hy
  have hyold (y : Y) (hy : J.projection y = x) : y ∈ J.original.V := by
    rw [J.vertexSet_original]
    change J.projection y ∈ M.V
    rw [hy]
    exact hxM
  have haH := hyold J.firstOld J.firstOld_projection
  have hcH := hyold J.lastOld J.lastOld_projection
  have heqU (y : Y) (hy : y ∈ J.original.V) (h : J.projection y = x) : π y = u :=
    hν (hπB y hy) huV ((hπpt y hy).trans (h.trans huX.symm))
  have hπfiber (y : Y) (hy : y ∈ J.original.V) (h : π y = u) :
      y ∈ ({J.firstOld, J.lastOld} : Set Y) :=
    J.contact_fiber ▸ (show y ∈ J.projection ⁻¹' {x} from
      mem_singleton_iff.mpr ((hπpt y hy).symm.trans ((congrArg ν h).trans huX)))
  have hπi : InjOn π (J.original.V \ {J.firstOld, J.lastOld}) := by
    intro y hy z hz' h
    by_contra hne
    have hyz := (hπpt y hy.1).symm.trans ((congrArg ν h).trans (hπpt z hz'.1))
    exact hy.2 (hπfiber y hy.1 (heqU y hy.1 (J.uniquely_lifted y z hne hy.1 hyz)))
  obtain ⟨π', hπ'o, hπ'b, hmap, hπ'i, hπ'onto, hπ'E⟩ :=
    pinched_projection_labels J.original_le π J.vertexSet_drawing J.edgeSet_drawing J.slit_incidence
      haH J.firstNew_fresh hcH (heqU J.firstOld haH J.firstOld_projection)
      (heqU J.lastOld hcH J.lastOld_projection) hπ hπi hπfiber hπE
  have hSbar := (annular_order_projects ss rr hbar).1
  have hRbar := (annular_order_projects ss rr hbar).2
  have hssV := hSbar.trans T.bar_subset
  have hrrV := hRbar.trans T.bar_subset
  have hidden (y : Y) (h : y ∈ J.drawing.V) (hne : y ≠ J.firstNew) : y ∈ J.original.V :=
    (mem_insert_iff.mp (J.vertexSet_drawing ▸ h)).resolve_left hne
  have hssπ (j : Fin (W.n + 1)) : π' (ss j.castSucc) = t' j := by
    have hy : ss j.castSucc ∈ J.original.V := hidden _ (hTV ▸ hssV (mem_range_self _)) (fun h =>
      Set.disjoint_left.mp hsep (mem_range_self _) ⟨0, hrr0.trans h.symm⟩)
    rw [hπ'o _ hy]
    apply hν (hπB _ hy) (A.old_bank_in_shell (ht'R ▸ mem_range_self j))
    exact (hπpt _ hy).trans ((hprojectS j).trans (hφ (t' j) (ht'R ▸ mem_range_self j)))
  have hrrπ (j : Fin (q + 1)) : π' (rr j) = r' j := by
    by_cases hj : j = 0
    · subst j
      exact (congrArg π' hrr0).trans (hπ'b.trans hr'0.symm)
    have hy : rr j ∈ J.original.V := hidden _ (hTV ▸ hrrV (mem_range_self _)) (fun h => hj (hrr (h.trans hrr0.symm)))
    rw [hπ'o _ hy]
    apply hν (hπB _ hy) (A.ring_vertices (A.ring_order_vertices ▸ hr'R ▸ mem_range_self j))
    exact (hπpt _ hy).trans ((hprojectR j hj).trans (hψ (r' j) (hr'R ▸ mem_range_self j)))
  have hsLast : π' (ss (Fin.last (W.n + 1))) = t' 0 := by
    rw [hssLast, hπ'o _ hcH, ht'0]
    exact heqU _ hcH J.lastOld_projection
  have hfront (y : Y) (hy : y ∈ V(T.G)) (hbank : π' y ∈ W.Ω.bar ∪ V(C i)) : y ∈ T.Ω.bar := by
    by_cases h : y = J.firstNew
    · exact hTbar.symm ▸ J.boundary_vertices.symm ▸ Or.inr h
    have hyH := hidden y (hTV ▸ hy) h
    have hypt := (hπpt y hyH).symm.trans (congrArg ν (hπ'o y hyH).symm)
    have hold {z : V} (hz : z ∈ W.Ω.bar) (he : J.projection y = ν z) : y ∈ T.Ω.bar := by
      have hpt : J.projection y ∈ discBd (ι '' W.disc) ∩ M.V := A.old_marked.symm ▸ ⟨z, hz, he.symm⟩
      exact hTbar.symm ▸ J.boundary_vertices.symm ▸ Or.inl (Or.inl hpt)
    rcases hbank with hD | hR
    · exact hold hD hypt
    · by_cases hx : J.projection y = x
      · exact hold hu (hx.trans huX.symm)
      have hyR : J.projection y ∈ discBd (ι '' R i) ∩ M.V :=
        A.ring_marked.symm ▸ ⟨π' y, A.ring_order_vertices.symm ▸ hR, hypt.symm⟩
      have hyouter : J.projection y ∈ discBd J.outerCap ∩ M.V := J.outerVertices.symm ▸ ⟨hyR, hx⟩
      exact hTbar.symm ▸ J.boundary_vertices.symm ▸ Or.inl (Or.inr hyouter)
  obtain ⟨k, arc, hk, hkLast, hcov, hroot, hport, hdepth, hzero, hpair⟩ :=
    schedule_annulus_from_projection hTr π' (hTG.symm ▸ hmap) (hTG.symm ▸ hπ'E) hfront A.noChord
      ss rr hss hrr hbar hsep
      (by rintro _ ⟨j, rfl⟩; exact hrrπ j ▸ A.ring_order_vertices ▸ hr'R ▸ mem_range_self j)
      (by
        rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ he
        exact congrArg rr (hr'I ((hrrπ j).symm.trans (he.trans (hrrπ k)))))
      (fun {a b c d} h₁ h₂ => hcross₁ (i := a) (j := b) (u := c) (v := d) h₁ h₂)
      (fun {a b c d} h₁ h₂ => hcross₂ (i := a) (u := b) (v := c) (w := d) h₁ h₂)
  refine weighted_cut_of_scheduled_annulus A.comp P A.nest A.ringDisc A.ringBd A.nested W A.subdisc A.outer
    A.noRingEdge A.shell_le_core A.ring_vertices A.core_eq A.ring_le_core A.interface A.ringClock A.ringOrder_Bd
    A.ring_agrees (A.ring_long_order hd hr'I hr'R) r' hr'I hr'R hr'C t' ht'R
    (annular_rotation_or_reversal W t' ht'R ht'C) ?_
  intro K old hOld hOldRoot hCommon
  have hLift (e : E) (he : e ∈ E(A.shell)) :
      ∃ f y z, T.G.IsLink f y z ∧ A.shell.IsLink e (π' y) (π' z) := by
    obtain ⟨f, y, z, hy, he'⟩ := hπLift e he
    refine ⟨f, y, z, hTG.symm ▸ hy.mono J.original_le, ?_⟩
    rw [hπ'o y hy.left_mem, hπ'o z hy.right_mem]
    exact he'
  exact splice_projected_pinched_annular_band (Nat.zero_lt_of_lt (A.ring_long_order hd hr'I hr'R))
    t' r' K A.old_le_new_core A.finite_core T.finite_V hCommon ss rr hss hsep π'
    (hTV.symm ▸ hss0.symm ▸ hssLast.symm ▸ hπ'i)
    (hTV.symm ▸ hss0.symm ▸ hssLast.symm ▸ hπ'onto)
    hssV hrrV hssπ hsLast hrrπ (hr'0.trans ht'0.symm)
    ⟨_, hTG.symm ▸ hss0.symm ▸ hrr0.symm ▸ J.slit_incidence⟩
    hLift old hOld hOldRoot k hk hkLast arc hcov hroot hport hdepth hzero hpair

end Paper2.ExtKNTW18Nest
