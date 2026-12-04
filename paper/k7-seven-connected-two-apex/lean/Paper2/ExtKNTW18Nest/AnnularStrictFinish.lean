module

public import Paper2.ExtKNTW18Nest.AnnularCompatible
import Paper2.ExtKNTW18Nest.AnnularBankOrder
import Paper2.ExtKNTW18Nest.AnnularStrictOrder
import Paper2.ExtKNTW18Nest.PinchedAnnulus
import Paper2.ExtKNTW18Nest.WeightedEar
import GraphMinor.GM11.PerimeterPull
import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}
variable {P : Presentation N} {s d : ℕ} {C : Fin s → Graph V E}
variable {R : Fin s → Set EuclideanPlane} {W : WeightedCut S U P C R d} {i : Fin s}

local notation "ι" => (OnePoint.some : EuclideanPlane → OnePoint EuclideanPlane)

private theorem weighted_cut_at_annular_slit (A : CompatibleAnnularShell W i) (hd : 1 ≤ d)
    {K L : Set (OnePoint EuclideanPlane)} (hK : IsClosedDisc K)
    (hKb : discBd K = ι '' discBd (R i)) (hDK : Disjoint (ι '' W.disc) K)
    (hKoff : Disjoint (discInt K) A.drawing.drawing.U)
    {x y : OnePoint EuclideanPlane} (hL : IsLineWithEnds L x y)
    (hx : x ∈ discBd (ι '' W.disc)) (hy : y ∈ discBd K)
    (hLD : L ∩ (ι '' W.disc) = {x}) (hLK : L ∩ K = {y})
    (hLM : L ∩ A.drawing.drawing.U ⊆ A.drawing.drawing.V ∩ {x}) :
    ∃ W' : WeightedCut S U P C R d, W'.disc = R i := by
  classical
  have hs : IsSphere (OnePoint EuclideanPlane) := ⟨Homeomorph.refl _⟩
  have hS := (GM11.IsSphere.isClosedSurface hs).1
  have hKnormal : A.drawing.drawing.IsNormal (discBd K) :=
    (A.newBd.trans hKb.symm) ▸ A.newNormal
  obtain ⟨Y, topY, f, H, hY, hdisc, hf, hHp, hHV, hbd, honto, hex, htwo,
    ⟨eb, hproj⟩, ⟨L₀, L₁, hLL, hŁd, hL₀, hL₁, hLf, hL'f⟩, he, hbdcomp⟩ :=
    open_annular_shell_drawing hS hs A.drawing.drawing A.oldDisc hK hDK A.oldOff hKoff
      A.oldNormal hKnormal hL hx hy hLD hLK hLM
  let := topY
  obtain ⟨T, hTG, hTΩ, hTr, ζ, hag⟩ := rural_society_of_opened_disc hY hdisc H
  obtain ⟨φ, zI, hzi, hzI, hagI⟩ := annular_bank_chart P.Γ W.closedDisc W.boundary W.agrees A.oldBd
  obtain ⟨ψ₀, zO, hzo, hzO, hagO₀⟩ := annular_bank_chart P.Γ (A.ringDisc i)
    A.ringOrder_Bd A.ring_agrees A.newBd
  let ψ := ψ₀.trans (Homeomorph.setCongr (A.newBd.trans hKb.symm))
  have hzO' : ∀ v ∈ A.ringOrder.bar, (ψ (zO v)).1 = ι (vertexPt P.Γ v) := hzO
  have hagO : SetAgreesWithOArcHomeo (fun v => {ι (vertexPt P.Γ v)}) A.ringOrder (discBd K) ψ := by
    refine ⟨fun v hv => (A.newBd.trans hKb.symm) ▸ hagO₀.1 v hv, hagO₀.2⟩
  let a := φ.symm ⟨x, hx⟩
  let c := ψ.symm ⟨y, hy⟩
  have ha : (φ a).1 = x := congrArg Subtype.val (φ.apply_symm_apply ⟨x, hx⟩)
  have hc : (ψ c).1 = y := congrArg Subtype.val (ψ.apply_symm_apply ⟨y, hy⟩)
  obtain ⟨eI, heI⟩ := he _ x (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨eO, heO⟩ := he _ y (Or.inr ⟨rfl, rfl⟩)
  have heI' : ∃ e : (f ⁻¹' (discBd (ι '' W.disc) \ {(φ a).1}) : Set Y) ≃ₜ
      (discBd (ι '' W.disc) \ {(φ a).1} : Set (OnePoint EuclideanPlane)), ∀ w, (e w).1 = f w.1 := by
    rw [ha]
    exact ⟨eI, heI⟩
  have heO' : ∃ e : (f ⁻¹' (discBd K \ {(ψ c).1}) : Set Y) ≃ₜ
      (discBd K \ {(ψ c).1} : Set (OnePoint EuclideanPlane)),
      ∀ w, (e w).1 = f w.1 := by
    rw [hc]
    exact ⟨eO, heO⟩
  obtain ⟨eI', heIf⟩ := heI'
  obtain ⟨eO', heOf⟩ := heO'
  obtain ⟨t, hti, htR, htC, htang, ht0⟩ := W.clockwise_bank_at_angle hagI a zI hzi hzI
  have hrNe : A.ringOrder.bar.Nonempty := by
    have h := A.long
    rw [← A.ring_order_vertices] at h
    exact (ncard_pos A.ringOrder.finite_bar).mp (by omega)
  obtain ⟨q, r, hri, hrR, hrC, hrang, _⟩ := clockwise_enumeration_from_angle
    (fun h k => (mem_singleton_iff.mp h).trans (mem_singleton_iff.mp k).symm)
    hagO hrNe c zO hzo (fun v hv => mem_singleton_iff.mpr (hzO' v hv))
  have hq := A.ring_long_order hd hri hrR
  let ν (v : V) := ι (vertexPt P.Γ v)
  have hν : InjOn ν V(A.shell) := fun _ hu _ hv eq =>
    vertexPt_injOn P.Γ (A.shell_le_graph.vertexSet_mono hu) (A.shell_le_graph.vertexSet_mono hv)
      ((OnePoint.isOpenEmbedding_coe (X := EuclideanPlane)).injective eq)
  have hrShell : range r ⊆ V(A.shell) := (hrR.trans A.ring_order_vertices).subset.trans A.ring_vertices
  obtain ⟨π, hπrange, hπf, hπe, hlift⟩ := annular_open_graph_projection A.drawing H f (t 0)
    ν A.drawing_points hHV honto eb hproj
  have hπV : MapsTo π H.V V(A.shell) := fun _ hv => hπrange ▸ mem_image_of_mem π hv
  have hmarkO : discBd K ∩ A.drawing.drawing.V = ν '' A.ringOrder.bar :=
    (A.newBd.trans hKb.symm) ▸ A.ring_marked
  have hfront : ∀ z ∈ V(T.G), π z ∈ W.Ω.bar ∪ V(C i) → z ∈ T.Ω.bar := by
    intro z hz hp
    have hzH : z ∈ H.V := (show z ∈ V(H.toGraph) from hTG ▸ hz)
    have hzbd : z ∈ bd Y := by
      rw [hbd]
      change f z ∈ discBd (ι '' W.disc) ∪ discBd K ∪ L
      rcases hp with h | h
      · have hmark : ν (π z) ∈ discBd (ι '' W.disc) ∩ A.drawing.drawing.V :=
          A.old_marked.symm ▸ mem_image_of_mem ν h
        exact Or.inl (Or.inl (hπf z hzH ▸ hmark.1))
      · have hmark : ν (π z) ∈ discBd K ∩ A.drawing.drawing.V :=
          hmarkO.symm ▸ mem_image_of_mem ν (A.ring_order_vertices.symm ▸ h)
        exact Or.inl (Or.inr (hπf z hzH ▸ hmark.1))
    exact hTΩ.symm ▸ ⟨hzH, hzbd⟩
  have hxrange : range (fun j => (φ (zI (t j))).1) = A.drawing.drawing.V ∩ discBd (ι '' W.disc) :=
    (annular_coordinate_range t htR (fun v => (φ (zI v)).1) ν hzI).trans
      (A.old_marked.symm.trans (inter_comm _ _))
  have hyrange : range (fun j => (ψ (zO (r j))).1) = A.drawing.drawing.V ∩ discBd K :=
    (annular_coordinate_range r hrR (fun v => (ψ (zO v)).1) ν hzO').trans
      (hmarkO.symm.trans (inter_comm _ _))
  have hΩ : T.Ω.bar = f ⁻¹' A.drawing.drawing.V ∩ bd Y := by rw [hTΩ, hHV]
  have hLC : L ∩ discBd (ι '' W.disc) = {(φ a).1} := by
    rw [ha]
    exact subset_antisymm ((inter_subset_inter_right L (discBd_subset _)).trans hLD.subset)
      (singleton_subset_iff.mpr ⟨hL.left_mem, hx⟩)
  have hLE : L ∩ discBd K = {(ψ c).1} := by
    rw [hc]
    exact subset_antisymm ((inter_subset_inter_right L (discBd_subset _)).trans hLK.subset)
      (singleton_subset_iff.mpr ⟨hL.right_mem, hy⟩)
  by_cases hxM : x ∉ A.drawing.drawing.V
  · have hπi : InjOn π H.V := by
      intro x' hx' y' hy' hxy
      by_contra hne
      have hp := hex x' y' hne hx' ((hπf x' hx').symm.trans (hxy ▸ hπf y' hy'))
      have hM : x' ∈ f ⁻¹' A.drawing.drawing.V := hHV ▸ hx'
      exact hxM (hp ▸ mem_preimage.mp hM)
    obtain ⟨b₀, hb₀, hb₀f⟩ := hLf.surjOn hL.left_mem
    have hb₀Bd : b₀ ∈ bd Y := hbd.symm ▸ Or.inr (hLL ▸ Or.inl hb₀ : b₀ ∈ f ⁻¹' L)
    let b := ζ.symm ⟨b₀, hb₀Bd⟩
    have hbζ : (ζ b).1 = b₀ := congrArg Subtype.val (ζ.apply_symm_apply ⟨b₀, hb₀Bd⟩)
    have hdrawL : Disjoint A.drawing.drawing.V L := Set.disjoint_left.mpr (by
      intro w hw hL
      have h := (hLM ⟨hL, A.drawing.drawing.V_subset_U hw⟩).2
      exact hxM (mem_singleton_iff.mp h ▸ hw))
    obtain ⟨ss, rr, τ, hτ, hssi, hrri, hpart, hsep, hspf, hrpf, hcr1, hcr2⟩ :=
      exists_lifted_annular_no_split_orders φ ψ ζ f a c b eI' eO' heIf heOf hbd
        (hbζ.symm ▸ hb₀f.symm ▸ hL.left_mem) hLC hLE
        (hDK.mono (discBd_subset _) (discBd_subset _)) hdrawL hΩ hag
        (fun j => zI (t j)) (fun j => zO (r j)) hxrange hyrange htang hrang
    have hsH : range ss ⊆ H.V := fun z hz => (hTΩ ▸ hpart.symm ▸ Or.inl hz : z ∈ H.V ∩ bd Y).1
    have hrH : range rr ⊆ H.V := fun z hz => (hTΩ ▸ hpart.symm ▸ Or.inr hz : z ∈ H.V ∩ bd Y).1
    let t' := t ∘ τ
    have hts (j : Fin (W.n + 1)) : π (ss j) = t' j := by
      have hm := hsH (mem_range_self j)
      exact hν (hπV hm) (A.old_bank_in_shell (htR ▸ mem_range_self (τ j)))
        ((hπf _ hm).trans ((hspf j).trans (hzI _ (htR ▸ mem_range_self (τ j)))))
    have hrr (j : Fin (q + 1)) : π (rr j) = r j := by
      have hm := hrH (mem_range_self j)
      exact hν (hπV hm) (hrShell (mem_range_self j))
        ((hπf _ hm).trans ((hrpf j).trans (hzO' _ (hrR ▸ mem_range_self j))))
    have hτb : Function.Bijective τ := hτ.elim (fun h => h.symm ▸ Function.bijective_id)
      (fun h => h.symm ▸ Fin.rev_bijective)
    have ht'R : range t' = W.Ω.bar := by
      change range (t ∘ τ) = _
      rw [range_comp, hτb.2.range_eq, image_univ, htR]
    obtain ⟨k, hk⟩ := W.clockwise_enum_rotation t htR htC
    have ht'order : (∃ k : Fin (W.n + 1), ∀ j, t' j = W.t (j + k)) ∨
        (∃ k : Fin (W.n + 1), ∀ j, t' j = W.t (k - j)) := by
      rcases hτ with h | h
      · exact Or.inl ⟨k, fun j => by simpa [t', h] using hk j⟩
      · refine Or.inr ⟨k + Fin.last W.n, fun j => ?_⟩
        have he : Fin.rev j + k = k + Fin.last W.n - j := by rw [← Fin.last_sub]; abel
        simpa [t', h, he] using hk (Fin.rev j)
    obtain ⟨block, arcs, hblock, hblLast, hcov, hroot, hports, hload, hzero, hpair⟩ :=
      schedule_annulus_from_projection hTr (A := W.Ω.bar) (C := V(C i)) π
        (hTG.symm ▸ hπV) (hTG.symm ▸ fun e x y h => Or.inr (hπe e x y h)) hfront
        (fun hP hne hu hv hV => A.noChord hP hne hu hv hV)
        ss rr hssi hrri hpart hsep (by rintro _ ⟨j, rfl⟩; exact hrr j ▸ A.ring_order_vertices ▸ hrR ▸ mem_range_self j)
        (hπi.mono hrH) hcr1 hcr2
    apply weighted_cut_of_scheduled_annulus A.comp P A.nest A.ringDisc A.ringBd A.nested W
      A.subdisc A.outer A.noRingEdge A.shell_le_core A.ring_vertices A.core_eq A.ring_le_core A.interface
      A.ringClock A.ringOrder_Bd A.ring_agrees hq r hri hrR (Or.inl hrC) t' ht'R ht'order
    intro K a ha har hcommon
    exact splice_projected_annular_band (Nat.zero_lt_of_lt hq) t' r K A.old_le_new_core A.finite_core
      hcommon ss rr π hπi hπrange hsH hrH hts hrr hlift a ha har block hblock hblLast arcs
      (hTG ▸ hcov) hroot hports (hTG ▸ hload) (hTG ▸ hzero) hpair
  · have hxM : x ∈ A.drawing.drawing.V := not_not.mp hxM
    have : T2Space Y := hY.2.1
    obtain ⟨u₀, v₀, u₁, v₁, hLu, hLv, hu₀, hv₀, hu₁, hv₁, hxu, hyv, hu₀cl, hu₁cl, hv₀cl, hv₁cl⟩ :=
      opened_annular_slit_endpoints hf (show IsOArc (bd Y) from ⟨ζ⟩) A.oldDisc hK hDK hL hx hy
        hLD hLK hbd hLL hŁd hL₀ hL₁ hLf hL'f
    obtain ⟨u, v, u', v', hu, hv, hu', hv', b, hbA, hbU, hbV, hExt⟩ :=
      opened_annular_extreme_angles f A.oldDisc hK hDK hLD hLK hLu hLv hŁd hLL hbd eI eO
        hu₀cl hu₁cl hv₀cl hv₁cl ζ
    have hLb : f (ζ b).1 ∈ L := hLf.mapsTo hbA
    have hsplit : f ⁻¹' ({(φ a).1} : Set (OnePoint EuclideanPlane)) = {(ζ u).1, (ζ u').1} := by
      rw [ha, hxu]
      exact congrArg₂ (fun y z : Y => ({y, z} : Set Y)) hu.symm hu'.symm
    have hdrawL : A.drawing.drawing.V ∩ L ⊆ {(φ a).1} := by
      intro w hw
      rw [ha]
      exact (hLM ⟨hw.2, A.drawing.drawing.V_subset_U hw.1⟩).2
    obtain ⟨w, hwΩ, hew⟩ : x ∈ ν '' W.Ω.bar := A.old_marked ▸ ⟨hx, hxM⟩
    have ha0 : zI (t 0) = a := by
      have hwa := φ.injective (Subtype.ext ((hzI w hwΩ).trans (hew.trans ha.symm)))
      rw [ht0 w hwΩ hwa]
      exact hwa
    let ξ (j : Fin (W.n + 1)) := zI (t j)
    let g (j : Fin (W.n + 1)) := (φ (ξ j)).1
    have hgi : Function.Injective g := fun _ _ h => htang.injective
      (congrArg a.angleDiff (φ.injective (Subtype.ext h)))
    have hg0 : g 0 = (φ a).1 := congrArg (fun w => (φ w).1) ha0
    have hxTail : range (fun j : Fin W.n => (φ (ξ j.succ)).1) =
        (A.drawing.drawing.V ∩ discBd (ι '' W.disc)) \ {(φ a).1} := by
      change range (fun j : Fin W.n => g j.succ) = _
      rw [← hg0, ← hxrange]
      ext z
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨mem_range_self j.succ, fun h => Fin.succ_ne_zero j (hgi (mem_singleton_iff.mp h))⟩
      · rintro ⟨⟨j, rfl⟩, hn⟩
        refine Fin.cases ?_ (fun j _ => mem_range_self j) j hn
        exact fun h => (h rfl).elim
    have hIbd : f ⁻¹' (discBd (ι '' W.disc) \ {(φ a).1}) ⊆ bd Y :=
      hbd.symm ▸ preimage_mono (sdiff_subset.trans (subset_union_left.trans subset_union_left))
    obtain ⟨mid, hmid⟩ := (connected_opened_punctured_bank ⟨φ⟩ ζ f (φ a).1 eI' hIbd).1
    have hmid' : mid ∈ (Subtype.val ∘ ζ) ⁻¹' (f ⁻¹' (discBd (ι '' W.disc) \ {x})) := by
      exact ha ▸ hmid
    obtain ⟨ss, rr, τ, hτ, hssi, hrri, hpart, hsep, hspf, hrpf, hcr1, hcr2⟩ :=
      exists_lifted_annular_split_orders φ ψ ζ f a c b u u' eI' eO' heIf heOf hbd hLb hLC hLE
        (hDK.mono (discBd_subset _) (discBd_subset _)) hdrawL (ha.symm ▸ hxM) hsplit
        (by
          rcases hExt with ⟨hI, hO, hIO, he⟩ | ⟨hI, hO, hIO, he⟩
          · refine Or.inl ⟨((hI _ hmid').1.trans (hI _ hmid').2), ?_, ?_⟩
            · exact fun z hz => hI _ (ha ▸ hz)
            · exact fun z hz => he.trans (hO _ (hc ▸ hz)).1
          · refine Or.inr ⟨((hI _ hmid').1.trans (hI _ hmid').2), ?_, ?_⟩
            · exact fun z hz => hI _ (ha ▸ hz)
            · exact fun z hz => (hO _ (hc ▸ hz)).2.trans he)
        hΩ hag (fun j : Fin W.n => ξ j.succ) (fun j => zO (r j)) hxTail hyrange
        (fun i j h => htang (Fin.succ_lt_succ_iff.mpr h)) hrang
    have hsH : range ss ⊆ H.V := fun z hz => (hTΩ ▸ hpart.symm ▸ Or.inl hz : z ∈ H.V ∩ bd Y).1
    have hrH : range rr ⊆ H.V := fun z hz => (hTΩ ▸ hpart.symm ▸ Or.inr hz : z ∈ H.V ∩ bd Y).1
    obtain ⟨k, hk⟩ := W.clockwise_enum_rotation t htR htC
    obtain ⟨t', ht'R, ht'order, ht'0, hraw⟩ :
        ∃ t' : Fin (W.n + 1) → V, range t' = W.Ω.bar ∧
          ((∃ k : Fin (W.n + 1), ∀ j, t' j = W.t (j + k)) ∨
            (∃ k : Fin (W.n + 1), ∀ j, t' j = W.t (k - j))) ∧
          t' 0 = t 0 ∧ ∀ j : Fin (W.n + 1),
            splitBankPoints a a (fun j : Fin W.n => ξ j.succ) (τ j.castSucc) = zI (t' j) := by
      rcases hτ with h | h
      · refine ⟨t, htR, Or.inl ⟨k, hk⟩, rfl, fun j => ?_⟩
        change splitBankPoints a a (ξ ∘ Fin.succ) (τ j.castSucc) = ξ j
        simpa only [h, id_eq, show ξ 0 = a from ha0] using splitBankPoints_original ξ j
      · let t' (j : Fin (W.n + 1)) := t (-j)
        have ht'r : range t' = W.Ω.bar := by
          change range (t ∘ fun j => -j) = _
          have hsurj : Function.Surjective (fun j : Fin (W.n + 1) => -j) := fun j => ⟨-j, neg_neg j⟩
          rw [range_comp, hsurj.range_eq, image_univ, htR]
        refine ⟨t', ht'r, Or.inr ⟨k, fun j => ?_⟩, by simp [t'], fun j => ?_⟩
        · simpa only [t', show -j + k = k - j by abel] using hk (-j)
        · change splitBankPoints a a (ξ ∘ Fin.succ) (τ j.castSucc) = ξ (-j)
          simpa only [h, show ξ 0 = a from ha0] using splitBankPoints_reversed ξ j
    have hts (j : Fin (W.n + 1)) : π (ss j.castSucc) = t' j := by
      have hm := hsH (mem_range_self j.castSucc)
      exact hν (hπV hm) (A.old_bank_in_shell (ht'R ▸ mem_range_self j))
        ((hπf _ hm).trans ((hspf j.castSucc).trans
          ((congrArg (fun w => (φ w).1) (hraw j)).trans (hzI _ (ht'R ▸ mem_range_self j)))))
    have hrr (j : Fin (q + 1)) : π (rr j) = r j := by
      have hm := hrH (mem_range_self j)
      exact hν (hπV hm) (hrShell (mem_range_self j))
        ((hπf _ hm).trans ((hrpf j).trans (hzO' _ (hrR ▸ mem_range_self j))))
    let u' := ss (0 : Fin (W.n + 1)).castSucc
    let v' := ss (Fin.last (W.n + 1))
    have hu'f : f u' = x := by
      rw [← ha, ← hg0]
      exact (hπf _ (hsH (mem_range_self _))).symm.trans
        ((congrArg ν (hts 0)).trans (ht'0 ▸ (hzI _ (htR ▸ mem_range_self 0)).symm))
    have hv'f : f v' = x := by
      have h := hspf (Fin.last (W.n + 1))
      rw [splitBankPoints_last _ _ τ hτ, ha] at h
      exact h
    have hlast : π v' = t' 0 := by
      have hvH := hsH (mem_range_self (Fin.last (W.n + 1)))
      exact hν (hπV hvH) (A.old_bank_in_shell (ht'R ▸ mem_range_self 0))
        ((hπf _ hvH).trans (hv'f.trans (hu'f.symm.trans
          ((hπf _ (hsH (mem_range_self _))).symm.trans (congrArg ν (hts 0))))))
    have hfibre : f ⁻¹' ({x} : Set (OnePoint EuclideanPlane)) = {u', v'} := by
      symm
      refine eq_of_subset_of_ncard_le ?_ ?_ (hxu.symm ▸ (finite_singleton _).insert _)
      · rintro w (rfl | rfl)
        · exact hu'f
        · exact hv'f
      · rw [htwo _ hL.left_mem, ncard_pair (hssi.ne (Fin.castSucc_ne_last _))]
    have hπi : InjOn π (H.V \ {v'}) := by
      intro l hl m hm hp
      by_contra hlm
      have he := (hπf l hl.1).symm.trans (hp ▸ hπf m hm.1)
      have hlx := hex l m hlm hl.1 he
      have hmx := he.symm.trans hlx
      have hl' : l ∈ ({u', v'} : Set Y) := hfibre ▸ (show l ∈ f ⁻¹' ({x} : Set (OnePoint EuclideanPlane)) from hlx)
      have hm' : m ∈ ({u', v'} : Set Y) := hfibre ▸ (show m ∈ f ⁻¹' ({x} : Set (OnePoint EuclideanPlane)) from hmx)
      exact hlm ((hl'.resolve_right hl.2).trans (hm'.resolve_right hm.2).symm)
    have hrrOff : range rr ⊆ H.V \ {v'} := by
      intro w hw
      refine ⟨hrH hw, fun he => ?_⟩
      have hm : v' ∈ range rr := mem_singleton_iff.mp he ▸ hw
      exact Set.disjoint_left.mp hsep (mem_range_self (Fin.last (W.n + 1))) hm
    obtain ⟨block, arcs, hblock, hblLast, hcov, hroot, hports, hload, hzero, hpair⟩ :=
      schedule_annulus_from_projection hTr (A := W.Ω.bar) (C := V(C i)) π
        (hTG.symm ▸ hπV) (hTG.symm ▸ fun e x y h => Or.inr (hπe e x y h)) hfront
        (fun hP hne hu hv hV => A.noChord hP hne hu hv hV)
        ss rr hssi hrri hpart hsep (by rintro _ ⟨j, rfl⟩; exact hrr j ▸ A.ring_order_vertices ▸ hrR ▸ mem_range_self j)
        (hπi.mono hrrOff) hcr1 hcr2
    apply weighted_cut_of_scheduled_annulus A.comp P A.nest A.ringDisc A.ringBd A.nested W
      A.subdisc A.outer A.noRingEdge A.shell_le_core A.ring_vertices A.core_eq A.ring_le_core A.interface
      A.ringClock A.ringOrder_Bd A.ring_agrees hq r hri hrR (Or.inl hrC) t' ht'R ht'order
    intro K a ha har hcommon
    exact splice_projected_annular_band_at_split_foot (Nat.zero_lt_of_lt hq) t' r K
      A.old_le_new_core A.finite_core H.finite_V hcommon ss rr hssi hsep π hπi hπrange hsH hrH hts hlast
      hrr hlift a ha har block hblock hblLast arcs (hTG ▸ hcov) hroot hports (hTG ▸ hload) (hTG ▸ hzero) hpair

/-- Replace a compatible cut strictly inside its first missing long
ring by that ring, preserving the weighted traverser budget. -/
theorem weighted_cut_at_strict_annulus (A : CompatibleAnnularShell W i) (hd : 1 ≤ d)
    (hprior : ∀ j < i, R j ⊆ W.disc)
    (htight : ∀ (J : Graph V E) (D : Set EuclideanPlane), IsGraphCircuit N.G J →
      IsClosedDisc D → discBd D = graphDrawingSubgraphU P.Γ J →
      P.Δ₀ ⊆ D → D ⊆ R i → (∀ j < i, R j ⊆ interior D) → D = R i)
    (hstrict : W.disc ⊆ interior (R i)) :
    ∃ W' : WeightedCut S U P C R d, W'.disc = R i := by
  obtain ⟨K, L, x, y, hK, hKb, _, hmeet, hL, hx, hy, hLD, hLK, hLgraph⟩ :=
    exists_strict_annular_shell_slit A.comp P W hprior (A.ringDisc i) hstrict
      (A.nest.1 i) (A.ringBd i) htight A.shell_le_graph A.source_shell A.source_old_edges A.source_ring_edges
  have hDK : Disjoint (ι '' W.disc) K := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨w, hw, rfl⟩ hwK
    have hwI := hstrict hw
    have hwB : ι w ∈ discBd K := hmeet ▸ ⟨mem_image_of_mem ι (interior_subset hwI), hwK⟩
    obtain ⟨z, hz, he⟩ := hKb ▸ hwB
    have hzw := (OnePoint.isOpenEmbedding_coe (X := EuclideanPlane)).injective he
    exact (frontier_eq_discBd_plane (A.ringDisc i) ▸ hzw ▸ hz : w ∈ frontier (R i)).2 hwI
  have hKoff : Disjoint (discInt K) A.drawing.drawing.U := by
    refine Set.disjoint_left.mpr ?_
    intro w hw hU
    have hwR : w ∈ ι '' (R i) := image_mono (A.source_shell.trans sdiff_subset) (A.drawing_U ▸ hU)
    exact hw.2 (hmeet ▸ ⟨hwR, hw.1⟩)
  have hLN : L ∩ A.drawing.drawing.U ⊆ A.drawing.drawing.V ∩ {x} := by
    intro w hw
    obtain ⟨h, v, hv, he⟩ := hLgraph w ⟨hw.1, A.drawing_U ▸ hw.2⟩
    exact ⟨he.symm ▸ A.drawing_points ⟨v, hv⟩ ▸ (A.drawing.iso.vertexEquiv ⟨v, hv⟩).2, h⟩
  exact weighted_cut_at_annular_slit A hd hK hKb hDK hKoff hL (A.oldBd.symm ▸ hx) hy hLD hLK hLN

end Paper2.ExtKNTW18Nest
