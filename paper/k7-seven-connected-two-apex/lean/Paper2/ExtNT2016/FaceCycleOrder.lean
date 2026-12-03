module

public import GraphMinor.GM07.Section11b
public import GraphMinor.GM09.Defs
public import GraphMinor.GM09.Section2e
public import Paper2.ExtNT2016.PolarFrame
import GraphMinor.GM11.RadialCorners
import GraphMinor.GM11.OArcCircuit
import GraphMinor.GM09.DiscDrawing
import GraphMinor.Surface.CircleMove

@[expose] public section

namespace Paper2.ExtNT2016

open Set Graph Topology Function GraphMinor GM07 GM09 Surface SimpleGraph OrdinaryPinwheel

private theorem circle_on_piece {n : ℕ} (hn : 0 < n) (z : Circle) :
    ∃ (i : Fin n) (t : unitInterval), (t : ℝ) < 1 ∧
      z = Circle.exp (2 * Real.pi * ((i.val : ℝ) + t) / n) := by
  obtain ⟨q, hq⟩ := ee_surjective z
  let u := Int.fract q
  have hu₀ : 0 ≤ u := Int.fract_nonneg _
  have hu₁ : u < 1 := Int.fract_lt_one _
  have hqu : ee q = ee u := ee_eq_iff.mpr ⟨⌊q⌋, (Int.fract_add_floor q).symm⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let x := (n : ℝ) * u
  have hx₀ : 0 ≤ x := mul_nonneg hn'.le hu₀
  have hx₁ : x < n := by
    have h := mul_lt_mul_of_pos_left hu₁ hn'
    simpa only [mul_one] using h
  have hm₀ : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx₀
  have hm₁ : ⌊x⌋ < (n : ℤ) := by
    exact_mod_cast (Int.floor_le x).trans_lt hx₁
  let k := ⌊x⌋.toNat
  have hk : (k : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg hm₀
  have hk' : k < n := by exact_mod_cast (hk.symm ▸ hm₁)
  let i : Fin n := ⟨k, hk'⟩
  let t : unitInterval := ⟨Int.fract x, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hkr : (k : ℝ) = (⌊x⌋ : ℤ) := by exact_mod_cast hk
  have hparam : ((i.val : ℝ) + (t : ℝ)) / n = u := by
    apply (div_eq_iff hn'.ne').mpr
    change (k : ℝ) + Int.fract x = u * (n : ℝ)
    rw [hkr, Int.floor_add_fract]
    exact mul_comm _ _
  refine ⟨i, t, Int.fract_lt_one _, ?_⟩
  rw [mul_div_assoc, hparam]
  exact (hq.symm.trans hqu)

/-- A cycle of arcs whose only overlaps are their shared ends registers
the vertices in the cyclic order of the specified boundary list. -/
theorem exists_ordered_boundary_of_arcs {V X : Type} [TopologicalSpace X] [T2Space X]
    {Ω : CyclicPerm V} {L : List V} (hL : Ω.IsOrbitList L)
    {ν : V → X} (hν : InjOn ν Ω.bar) {C : Set X}
    (γ : Fin L.length → ContinuousMap unitInterval X) (hγ : ∀ i, Injective (γ i))
    (h₀ : ∀ i, γ i 0 = ν (L.get i))
    (h₁ : ∀ i, γ i 1 = ν (L.get (finNext (List.length_pos_of_ne_nil hL.2.1) i)))
    (hsep : ∀ i j, i ≠ j → range (γ i) ∩ range (γ j) ⊆
      {γ i 0, γ i 1} ∩ {γ j 0, γ j 1})
    (hC : C = ⋃ i, range (γ i)) :
    ∃ φ : Circle ≃ₜ C, AgreesWithOArcHomeo ν Ω C φ := by
  classical
  have hn := List.length_pos_of_ne_nil hL.2.1
  have hn' : (0 : ℝ) < L.length := by exact_mod_cast hn
  have hmatch (i : Fin L.length) : γ i 1 = γ (finNext hn i) 0 :=
    (h₁ i).trans (h₀ (finNext hn i)).symm
  let loop := concatLoop hn γ hmatch
  have hInject : Injective (loop : Circle → X) := by
    intro z w he
    obtain ⟨i, t, ht, hz⟩ := circle_on_piece hn z
    obtain ⟨j, s, hs, hw⟩ := circle_on_piece hn w
    have he' : γ i t = γ j s := by
      rw [hz, hw] at he
      exact (concatLoop_exp_piece hn γ hmatch i t).symm.trans
        (he.trans (concatLoop_exp_piece hn γ hmatch j s))
    by_cases hij : i = j
    · subst j
      have hts := hγ i he'
      rw [hts] at hz
      exact hz.trans hw.symm
    · have hend := hsep i j hij ⟨⟨t, rfl⟩, ⟨s, he'.symm⟩⟩
      have hstart (k : Fin L.length) (a : unitInterval) (ha : (a : ℝ) < 1)
          (he : γ k a ∈ ({γ k 0, γ k 1} : Set X)) : γ k a = γ k 0 := by
        rcases he with he | he
        · exact he
        · exact (ha.ne (congrArg Subtype.val (hγ k (mem_singleton_iff.mp he)))).elim
      have hi := hstart i t ht hend.1
      have hj := hstart j s hs (he' ▸ hend.2)
      have hEq := (h₀ i).symm.trans (hi.symm.trans (he'.trans (hj.trans (h₀ j))))
      have hget (k : Fin L.length) : L.get k ∈ Ω.bar := hL.2.2.1 ▸ List.get_mem L k
      exact (hij ((List.nodup_iff_injective_get.mp hL.1) (hν (hget i) (hget j) hEq))).elim
  have hloop : range (loop : Circle → X) = C := (range_concatLoop hn γ hmatch).trans hC.symm
  have hEmb := (loop.continuous.isClosedEmbedding hInject).isEmbedding
  let φ := hEmb.toHomeomorph.trans (Homeomorph.setCongr hloop)
  let θ (v : V) : ℝ :=
    if hv : v ∈ L then 2 * Real.pi * (CyclicPerm.indexOfMem L hv : ℝ) / L.length else 0
  have hθget (i : ℕ) (hi : i < L.length) :
      θ (L[i]'hi) = 2 * Real.pi * (i : ℝ) / L.length := by
    have hmem : L[i]'hi ∈ L := List.getElem_mem hi
    simp only [θ, dite_eq_left hmem]
    rw [CyclicPerm.indexOfMem_getElem hL.1 hi]
  have hθ : IsValidAngle L θ := by
    constructor
    · intro i j hi hj hij
      rw [hθget i hi, hθget j hj]
      have h : (i : ℝ) < j := by exact_mod_cast hij
      have hπ := Real.pi_pos
      gcongr
    · intro i hi
      rw [hθget i hi, hθget 0 (Nat.zero_lt_of_lt hi)]
      simp only [Nat.cast_zero, mul_zero, zero_div, zero_add]
      have h : (i : ℝ) < L.length := by exact_mod_cast hi
      have hπ := Real.pi_pos
      rw [div_lt_iff₀ hn']
      gcongr
  have hpt (v : V) (hv : v ∈ Ω.bar) : (φ (Circle.exp (θ v))).1 = ν v := by
    have hvl : v ∈ L := by rwa [← hL.2.2.1] at hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hvl
    let i : Fin L.length := ⟨k, hk⟩
    change loop (Circle.exp (θ (L[k]'hk))) = ν (L[k]'hk)
    rw [hθget k hk]
    simpa [i] using (concatLoop_exp_piece hn γ hmatch i 0).trans (h₀ i)
  refine ⟨φ, ⟨fun v hv => hpt v hv ▸ (φ (Circle.exp (θ v))).2, ?_⟩⟩
  intro v₁ v₂ v₃ hcw
  obtain ⟨t₁, t₂, t₃, h₁₂, h₂₃, h₃₁, h₁', h₂', h₃'⟩ :=
    exists_angles_of_isClockwise3 hL hθ
      (f := fun t => (φ (Circle.exp t)).1)
      (fun t => by rw [circle_exp_add_two_pi])
      (T := fun v => {ν v}) (fun v hv => mem_singleton_iff.mpr (hpt v hv)) hcw
  exact ⟨t₁, t₂, t₃, h₁₂, h₂₃, h₃₁, mem_singleton_iff.mp h₁', mem_singleton_iff.mp h₂',
    mem_singleton_iff.mp h₃'⟩

/-- A drawn cycle registers its labels on any boundary that its edge
closures cover. -/
theorem exists_ordered_boundary_of_drawing {V β X : Type} [TopologicalSpace X] [T2Space X] [Nonempty X]
    {H : Graph V β} (Γ : GraphDrawing H X) {Ω : CyclicPerm V} {L : List V}
    (hL : Ω.IsOrbitList L) (hLen : 1 < L.length) (hverts : ∀ i : Fin L.length, L.get i ∈ V(H))
    (e : Fin L.length ↪ E(H))
    (hlink : ∀ i, H.IsLink (e i).1 (L.get i) (L.get (finNext (List.length_pos_of_ne_nil hL.2.1) i)))
    {C : Set X} (hC : C = ⋃ i, closure (Γ.iso.edgeEquiv (e i)).1) :
    ∃ φ : Circle ≃ₜ C, AgreesWithOArcHomeo (faceFramePoint Γ) Ω C φ := by
  let ν := faceFramePoint Γ
  have hn := List.length_pos_of_ne_nil hL.2.1
  let f (i : Fin L.length) := Γ.iso.edgeEquiv (e i)
  have hV : Ω.bar ⊆ V(H) := by
    intro v hv
    have hvl : v ∈ L := by rwa [← hL.2.2.1] at hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hvl
    exact hverts ⟨k, hk⟩
  have hNext (i : Fin L.length) : i ≠ finNext hn i := by
    intro h
    have he : i.val = (i.val + 1) % L.length := congrArg Fin.val h
    by_cases hi : i.val + 1 < L.length
    · rw [Nat.mod_eq_of_lt hi] at he
      omega
    · have hlast : i.val + 1 = L.length := by have := i.isLt; omega
      rw [hlast, Nat.mod_self] at he
      omega
  have hend (i : Fin L.length) :
      closure (f i).1 ∩ Γ.drawing.V = {ν (L.get i), ν (L.get (finNext hn i))} := by
    let u : V(H) := ⟨L.get i, hverts i⟩
    let v : V(H) := ⟨L.get (finNext hn i), hverts (finNext hn i)⟩
    have h := (Γ.iso.isLink_iff (e i) u v).mp (hlink i)
    rw [← faceFramePoint_eq Γ u, ← faceFramePoint_eq Γ v] at h
    exact h.2.2.2
  have hArcs (i : Fin L.length) : IsLineWithEnds (closure (f i).1)
      (ν (L.get i)) (ν (L.get (finNext hn i))) := by
    have hne := (List.nodup_iff_injective_get.mp hL.1).ne (hNext i)
    have hνne := (faceFramePoint_injOn Γ).ne (hverts i) (hverts (finNext hn i)) hne
    exact GM11.isLine_closure (f i).2 hνne (hend i)
  choose a ha hRange h₀ h₁ using fun i => (hArcs i).exists_arc
  let γ (i : Fin L.length) : ContinuousMap unitInterval X := ⟨a i, (ha i).1⟩
  have hsep (i j : Fin L.length) (hne : i ≠ j) :
      range (γ i) ∩ range (γ j) ⊆ {γ i 0, γ i 1} ∩ {γ j 0, γ j 1} := by
    change range (a i) ∩ range (a j) ⊆ _
    rw [hRange i, hRange j]
    rintro x ⟨hxi, hxj⟩
    have hef : (f i).1 ≠ (f j).1 := fun h =>
      hne (e.injective (Γ.iso.edgeEquiv.injective (Subtype.ext h)))
    have hxV := GM11.closure_inter_subset_V (f i).2 (f j).2 hef ⟨hxi, hxj⟩
    change x ∈ ({a i 0, a i 1} : Set X) ∩ {a j 0, a j 1}
    rw [h₀, h₁, h₀, h₁, ← hend i, ← hend j]
    exact ⟨⟨hxi, hxV⟩, ⟨hxj, hxV⟩⟩
  have hC' : C = ⋃ i, range (γ i) := by
    rw [hC]
    congr 1
    funext i
    exact (hRange i).symm
  exact exists_ordered_boundary_of_arcs hL ((faceFramePoint_injOn Γ).mono hV) γ
    (fun i => (ha i).2) h₀ h₁ hsep hC'

/-- Containment of the drawn cycle in a circle boundary suffices for registration. -/
theorem exists_ordered_boundary_of_drawing_subset
    {V β X : Type} [TopologicalSpace X] [T2Space X] [Nonempty X]
    {H : Graph V β} (Γ : GraphDrawing H X) {Ω : CyclicPerm V} {L : List V}
    (hL : Ω.IsOrbitList L) (hLen : 1 < L.length) (hverts : ∀ i : Fin L.length, L.get i ∈ V(H))
    (e : Fin L.length ↪ E(H))
    (hlink : ∀ i, H.IsLink (e i).1 (L.get i) (L.get (finNext (List.length_pos_of_ne_nil hL.2.1) i)))
    {C : Set X} (hC : IsOArc C) (hsub : ∀ i, closure (Γ.iso.edgeEquiv (e i)).1 ⊆ C) :
    ∃ φ : Circle ≃ₜ C, AgreesWithOArcHomeo (faceFramePoint Γ) Ω C φ := by
  let U := ⋃ i, closure (Γ.iso.edgeEquiv (e i)).1
  obtain ⟨φ, hφ⟩ := exists_ordered_boundary_of_drawing Γ hL hLen hverts e hlink (C := U) rfl
  have he : U = C := GM11.eq_of_oArc_subset ⟨φ⟩ hC (iUnion_subset hsub)
  exact he ▸ ⟨φ, hφ⟩

/-- Consecutive boundary-list vertices on their designated replacement
paths suffice to register all faces of the polar ladder drawing. -/
theorem exists_polar_ladder_face_drawing {V : Type} [Finite V] {G : SimpleGraph V}
    (S : LadderSubdivision G)
    (hAdj : ∀ (F : LadderFace) (i : Fin (F.boundaryList S).length),
      ∃ e, F.uses e ∧ (S.path e).toSubgraph.Adj ((F.boundaryList S).get i)
        ((F.boundaryList S).get (finNext (List.length_pos_of_ne_nil (FaceAllocation.boundaryList_ne_nil F)) i))) :
    Nonempty (LadderFaceDrawing S (OnePoint EuclideanPlane)) := by
  classical
  obtain ⟨Γ, hU, _, _, hEdge⟩ := exists_polar_ladder_drawing S
  have hFrame : Γ.drawing.U ⊆ ladderPolarFrame := hU.symm ▸ iUnion_subset polarLine_subset_frame
  refine ⟨polarLadderFaceDrawing Γ hFrame ?_⟩
  intro F
  let L := F.boundaryList S
  have hLen : 4 ≤ L.length := F.boundaryList_length S
  have hn := List.length_pos_of_ne_nil (FaceAllocation.boundaryList_ne_nil (S := S) F)
  let n (i : Fin L.length) := finNext hn i
  have hL : (F.order S).IsOrbitList L :=
    CyclicPerm.isOrbitList_ofNodupList L (F.boundaryList_nodup S) (FaceAllocation.boundaryList_ne_nil F)
  let H := (ladderFrameSociety S).G
  have hverts (i : Fin L.length) : L.get i ∈ V(H) := by
    change (F.boundaryList S).get i ∈ V((ladderFrameSociety S).G)
    rw [ladderFrameSociety_verts]
    exact F.boundary_subset S ((F.mem_boundaryList S _).mp (List.get_mem _ _))
  choose d hd hAdj' using hAdj F
  let a (i : Fin L.length) : Sym2 V := s(L.get i, L.get (n i))
  have haPath (i : Fin L.length) : a i ∈ (S.path (d i)).edgeSet := by
    rw [← Walk.edgeSet_toSubgraph]
    exact (S.path (d i)).toSubgraph.mem_edgeSet.mpr (hAdj' i)
  have haH (i : Fin L.length) : a i ∈ E(H) := by
    change a i ∈ E((ladderFrameSociety S).G)
    rw [ladderFrameSociety_edges]
    have hle : (S.path (d i)).toSubgraph ≤ S.carrier := le_iSup (fun e => (S.path e).toSubgraph) (d i)
    exact Subgraph.edgeSet_mono hle ((Walk.edgeSet_toSubgraph _).symm ▸ haPath i)
  let e : Fin L.length ↪ E(H) := by
    refine ⟨fun i => ⟨a i, haH i⟩, fun i j he => ?_⟩
    have he' : a i = a j := congrArg Subtype.val he
    have hInj := List.nodup_iff_injective_get.mp (F.boundaryList_nodup S)
    rcases Sym2.eq_iff.mp he' with he | he
    · exact hInj he.1
    · have hi : i.val = (j.val + 1) % L.length := congrArg Fin.val (hInj he.1)
      have hj : (i.val + 1) % L.length = j.val := congrArg Fin.val (hInj he.2)
      have hi' := i.isLt
      have hj' := j.isLt
      by_cases h₁ : i.val + 1 < L.length
      · rw [Nat.mod_eq_of_lt h₁] at hj
        by_cases h₂ : j.val + 1 < L.length
        · rw [Nat.mod_eq_of_lt h₂] at hi
          omega
        · have hlast : j.val + 1 = L.length := by omega
          rw [hlast, Nat.mod_self] at hi
          omega
      · have hlast : i.val + 1 = L.length := by omega
        rw [hlast, Nat.mod_self] at hj
        have h₂ : j.val + 1 < L.length := by omega
        rw [Nat.mod_eq_of_lt h₂] at hi
        omega
  have hlink (i : Fin L.length) : H.IsLink (e i).1 (L.get i) (L.get (n i)) :=
    (ladderFrameSociety_le S).isLink_iff'.mpr
      ⟨⟨rfl, G.mem_edgeSet.mpr ((S.path (d i)).toSubgraph.adj_sub (hAdj' i))⟩, haH i⟩
  have hsub (i : Fin L.length) : closure (Γ.iso.edgeEquiv (e i)).1 ⊆ discBd (polarFaceDisc F) :=
    (hEdge (d i) (e i) (haPath i)).trans (polarLine_subset_face_boundary (hd i))
  exact exists_ordered_boundary_of_drawing_subset Γ hL (by omega) hverts e hlink
    (polarFaceDisc_closed F).isOArc_discBd hsub

end Paper2.ExtNT2016
