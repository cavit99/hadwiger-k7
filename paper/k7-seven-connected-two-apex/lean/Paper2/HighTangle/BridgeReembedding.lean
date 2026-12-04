module

public import Paper2.HighTangle.RegisteredBoundary
public import Paper2.HighTangle.TaperedHub
import Paper2.HighTangle.TorsoTriangle
import GraphMinor.HP25.Prop32
import GraphMinor.HP25.SplitTools
import Mathlib.Data.Finset.Sort

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.Surface

variable {V : Type} {G : SimpleGraph V}

private theorem extend_induced_drawing {R : Set V} (d : PlaneEmbedding (G.induce R) univ) :
    ∃ e : PlaneEmbedding G R, (∀ v : R, e.pt v = d.pt v) ∧ e.U = d.U := by
  classical
  let pt (v : V) := if hv : v ∈ R then d.pt ⟨v, hv⟩ else 0
  let line (u v : V) :=
    if h : u ∈ R ∧ v ∈ R then d.line ⟨u, h.1⟩ ⟨v, h.2⟩ else ∅
  have hp {v : V} (hv : v ∈ R) : pt v = d.pt ⟨v, hv⟩ := dite_eq_left hv
  have hl {u v : V} (hu : u ∈ R) (hv : v ∈ R) :
      line u v = d.line ⟨u, hu⟩ ⟨v, hv⟩ := dite_eq_left ⟨hu, hv⟩
  let e : PlaneEmbedding G R := {
    pt := pt
    line := line
    finite := by
      let _ : Finite R := Finite.of_finite_univ d.finite
      exact finite_coe_iff.1 inferInstance
    injOn := fun u hu v hv h => by
      rw [hp hu, hp hv] at h
      exact congrArg Subtype.val (d.injOn trivial trivial h)
    line_comm := fun u v => by
      by_cases h : u ∈ R ∧ v ∈ R
      · rw [hl h.1 h.2, hl h.2 h.1, d.line_comm]
      · have h' : ¬ (v ∈ R ∧ u ∈ R) := fun h' => h ⟨h'.2, h'.1⟩
        simp only [line, dite_eq_right h, dite_eq_right h']
    isLine := fun u hu v hv a => by
      rw [hl hu hv, hp hu, hp hv]
      exact d.isLine _ trivial _ trivial a
    inter := by
      intro u hu v hv w hw x hx a b hn z hz
      rw [hl hu hv, hl hw hx] at hz
      have hn' : s((⟨u, hu⟩ : R), ⟨v, hv⟩) ≠ s(⟨w, hw⟩, ⟨x, hx⟩) := by
        intro h
        exact hn (congrArg (Sym2.map Subtype.val) h)
      obtain ⟨y, ⟨hy₁, hy₂⟩, hy⟩ :=
        d.inter ⟨u, hu⟩ trivial ⟨v, hv⟩ trivial ⟨w, hw⟩ trivial ⟨x, hx⟩ trivial a b hn' hz
      exact ⟨y.val, ⟨hy₁.imp (congrArg Subtype.val) (congrArg Subtype.val),
        hy₂.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩, (hp y.2).trans hy⟩
    avoid := fun u hu v hv a w hw h => by
      rw [hp hw, hl hu hv] at h
      exact (d.avoid ⟨u, hu⟩ trivial ⟨v, hv⟩ trivial a ⟨w, hw⟩ trivial h).imp (congrArg Subtype.val)
        (congrArg Subtype.val) }
  refine ⟨e, fun v => hp v.2, Subset.antisymm ?_ ?_⟩
  · rintro z (⟨v, hv, rfl⟩ | h)
    · rw [show e.pt v = _ from hp hv]
      exact d.pt_mem_U (u := ⟨v, hv⟩) trivial
    · obtain ⟨u, hu, h⟩ := mem_iUnion₂.1 h
      obtain ⟨v, hv, h⟩ := mem_iUnion₂.1 h
      obtain ⟨a, hz⟩ := mem_iUnion.1 h
      rw [show e.line u v = _ from hl hu hv] at hz
      exact d.line_subset_U (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) trivial trivial a hz
  · rintro z (⟨v, _, rfl⟩ | h)
    · rw [← show e.pt v = _ from hp v.2]
      exact e.pt_mem_U v.2
    · obtain ⟨u, _, h⟩ := mem_iUnion₂.1 h
      obtain ⟨v, _, h⟩ := mem_iUnion₂.1 h
      obtain ⟨a, hz⟩ := mem_iUnion.1 h
      rw [← show e.line u v = _ from hl u.2 v.2] at hz
      exact e.line_subset_U u.2 v.2 a hz

/-- Restore a disc-drawn bridge in a planar drawing of its replacement hub.
The original cycle is retained outside the bridge, and the increasing
indices of its attachment vertices register both copies of its boundary. -/
theorem planar_of_registered_bridge [Finite V] {B R : Set V} {H : SimpleGraph V}
    (d : PlaneEmbedding H R) {A : Set ℂ} (hA : IsClosedDisc A) (hd : d.U ⊆ A)
    (hBridge : B ∪ boundary G B ⊆ R)
    (hEdges : ∀ {u v}, G.Adj u v → u ∈ B ∨ v ∈ B → H.Adj u v)
    (C : List ↥Bᶜ) (hC : IsCycleList (G.induce Bᶜ) C)
    (hD : IsCycleList H (C.map Subtype.val)) (hR : ∀ v ∈ C.map Subtype.val, v ∈ R)
    (hbd : discBd A = d.cycleImage (C.map Subtype.val))
    {k : ℕ} (idx : Fin (k + 3) ↪o Fin C.length)
    (hmarks : range (fun i => (C.get (idx i)).val) = boundary G B)
    (hplanar : IsPlanar (addExteriorVertex (G.induce Bᶜ) (Subtype.val ⁻¹' boundary G B))) :
    IsPlanar G := by
  classical
  obtain ⟨D⟩ := hplanar
  obtain ⟨out, Δ, hΔ, _, _, _, hΔout, hbdout⟩ := plane_tapered_disc_at_hub D
  obtain ⟨e, he, hU⟩ := extend_induced_drawing out
  let inside := d.restrict hBridge
  let x (i : Fin (k + 3)) := C.get (idx i)
  have hx : Function.Injective x := List.nodup_iff_injective_get.1 hC.2.1 |>.comp idx.injective
  have hxB (i : Fin (k + 3)) : (x i).val ∈ boundary G B := hmarks ▸ mem_range_self i
  have hxR (i : Fin (k + 3)) : (x i).val ∈ R := hBridge (Or.inr (hxB i))
  let u : Fin (k + 3) ↪ ℂ := ⟨fun i => d.pt (x i).val, fun i j h =>
    hx (Subtype.ext (d.injOn (hxR i) (hxR j) h))⟩
  let v : Fin (k + 3) ↪ ℂ := ⟨fun i => out.pt (x i), fun _ _ h =>
    hx (out.injOn trivial trivial h)⟩
  have hu i : u i ∈ discBd A := by
    rw [hbd]
    exact d.pt_mem_cycleImage hD hR (List.mem_map_of_mem (List.get_mem C (idx i)))
  have hv i : v i ∈ discBd Δ := by
    have hz : v i ∈ out.pt '' (Subtype.val ⁻¹' boundary G B) := ⟨x i, hxB i, rfl⟩
    exact (show v i ∈ discBd Δ ∩ out.U from hbdout.symm ▸ hz).1
  have havoid : Disjoint (discInt Δ) (out.cycleImage C) := by
    apply Set.disjoint_left.2
    intro z hzi hzc
    have hzout := out.cycleImage_subset_U hC (fun _ _ => mem_univ _) hzc
    have hzm : z ∈ out.pt '' (Subtype.val ⁻¹' boundary G B) :=
      hΔout ▸ ⟨hzi.1, hzout⟩
    have hzb : z ∈ discBd Δ := (show z ∈ discBd Δ ∩ out.U from hbdout.symm ▸ hzm).1
    exact hzi.2 hzb
  have horder i j l (hi : 0 < i) (hij : i < j) (hjl : j < l) :
      PairsCrossOn (discBd A) (u 0) (u j) (u i) (u l) ∧
      PairsCrossOn (discBd Δ) (v 0) (v j) (v i) (v l) := by
    have h₀ := idx.strictMono hi
    have h₁ := idx.strictMono hij
    have h₂ := idx.strictMono hjl
    refine ⟨?_, plane_taper_preserves_alternation hΔ
      (out.isOArc_cycleImage hC (fun _ _ => mem_univ _)) havoid (hv 0) (hv j) (hv i) (hv l) ?_⟩
    · rw [hbd]
      simpa only [u, Function.Embedding.coeFn_mk, x, List.get_eq_getElem, List.getElem_map] using
        d.pairsCrossOn_cycleImage hD hR h₀ h₁ h₂
          (show (idx l).val < (C.map Subtype.val).length by simp)
    · simpa only [v, Function.Embedding.coeFn_mk, x, List.get_eq_getElem] using
        out.pairsCrossOn_cycleImage hC (fun _ _ => mem_univ _) h₀ h₁ h₂ (idx l).isLt
  obtain ⟨f, hfc, hfi, hfm, hf⟩ := disc_match_registered_boundaries hA hΔ u v hu hv horder
  have hin : inside.U ⊆ A := by
    apply (show inside.U ⊆ d.U from ?_).trans hd
    rintro z (⟨w, hw, rfl⟩ | h)
    · exact d.pt_mem_U (hBridge hw)
    · obtain ⟨w, hw, h⟩ := mem_iUnion₂.1 h
      obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 h
      obtain ⟨a, hz⟩ := mem_iUnion.1 h
      exact d.line_subset_U (hBridge hw) (hBridge hy) a hz
  obtain ⟨p, hpt, hpU⟩ := plane_drawing_image inside f (hfc.mono hin) (hfi.mono hin)
  have both : (B ∪ boundary G B) ∩ Bᶜ = boundary G B := by
    ext w
    constructor
    · rintro ⟨hw | hw, hw'⟩
      · exact (hw' hw).elim
      · exact hw
    · exact fun h => ⟨Or.inr h, h.1⟩
  have aligns : ∀ w ∈ (B ∪ boundary G B) ∩ Bᶜ, p.pt w = e.pt w := by
    rw [both]
    intro w hw
    obtain ⟨i, rfl⟩ := hmarks.symm ▸ hw
    exact congrFun hpt _ |>.trans ((hf i).trans (he (x i)).symm)
  refine planar_of_aligned_drawings p e (fun w => ?_) (fun {a b} hab => ?_) aligns ?_
  · by_cases hw : w ∈ B
    · exact Or.inl (Or.inl hw)
    · exact Or.inr hw
  · by_cases ha : a ∈ B
    · exact Or.inl ⟨Or.inl ha, (em (b ∈ B)).imp id (fun hb => ⟨hb, a, ha, hab.symm⟩),
        hEdges hab (Or.inl ha)⟩
    · by_cases hb : b ∈ B
      · exact Or.inl ⟨Or.inr ⟨ha, b, hb, hab⟩, Or.inl hb, hEdges hab (Or.inr hb)⟩
      · exact Or.inr ⟨ha, hb, hab⟩
  · rintro z ⟨hz₁, hz₂⟩
    rw [hpU] at hz₁
    have hzΔ := (image_subset_iff.2 (hfm.comp hin)) hz₁
    have hout : z ∈ out.pt '' (Subtype.val ⁻¹' boundary G B) := hΔout ▸ ⟨hzΔ, hU ▸ hz₂⟩
    obtain ⟨w, hw, hwz⟩ := hout
    have hw' : w.val ∈ (B ∪ boundary G B) ∩ Bᶜ := both.symm ▸ hw
    exact ⟨w.val, hw', (aligns _ hw').trans ((he w).trans hwz)⟩

/-- Planarity of the hub replacement preserves planarity of the original
graph whenever the replaced bridge was drawn inside its retained cycle. -/
theorem planar_of_replaced_bridge [Finite V] {B R : Set V} {H : SimpleGraph V}
    (d : PlaneEmbedding H R) {A : Set ℂ} (hA : IsClosedDisc A) (hd : d.U ⊆ A)
    (hBridge : B ∪ boundary G B ⊆ R)
    (hEdges : ∀ {u v}, G.Adj u v → u ∈ B ∨ v ∈ B → H.Adj u v)
    (C : List ↥Bᶜ) (hC : IsCycleList (G.induce Bᶜ) C)
    (hD : IsCycleList H (C.map Subtype.val)) (hR : ∀ v ∈ C.map Subtype.val, v ∈ R)
    (hbd : discBd A = d.cycleImage (C.map Subtype.val))
    (hmarks : ∀ v ∈ boundary G B, v ∈ C.map Subtype.val)
    (hsize : 3 ≤ (boundary G B).ncard)
    (hplanar : IsPlanar (addExteriorVertex (G.induce Bᶜ) (Subtype.val ⁻¹' boundary G B))) :
    IsPlanar G := by
  classical
  let J := Finset.univ.filter (fun i : Fin C.length => (C.get i).val ∈ boundary G B)
  have hJ : (fun i : Fin C.length => (C.get i).val) '' (↑J : Set (Fin C.length)) =
      boundary G B := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.1 hi).2
    · intro hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (hmarks v hv)
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hw
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hinj : Function.Injective (fun i : Fin C.length => (C.get i).val) :=
    Subtype.val_injective.comp (List.nodup_iff_injective_get.1 hC.2.1)
  have hcard : J.card = (boundary G B).ncard := by
    rw [← hJ, ncard_image_of_injective _ hinj, ncard_coe_finset]
  let k := J.card - 3
  have hk : J.card = k + 3 := by dsimp [k]; omega
  let idx := J.orderEmbOfFin hk
  have hidx : range (fun i => (C.get (idx i)).val) = boundary G B := by
    rw [show (fun i => (C.get (idx i)).val) = (fun i => (C.get i).val) ∘ idx from rfl,
      range_comp, Finset.range_orderEmbOfFin, hJ]
  exact planar_of_registered_bridge d hA hd hBridge hEdges C hC hD hR hbd idx hidx hplanar

/-- The annular cross follows from the separation data of the drawing.
If the cross is absent, contract the surviving completed bridge and
restore its original disc drawing at the resulting hub. -/
theorem annular_cross_of_disc_bridge [Finite V] (yu : Yu2003_2_4)
    (hG : IsKConnected 4 G) (hNonplanar : ¬ IsPlanar G)
    {S B R : Set V} {H : SimpleGraph V}
    (d : PlaneEmbedding H R) {A : Set ℂ} (hA : IsClosedDisc A) (hd : d.U ⊆ A)
    (hBridge : B ∪ boundary G B ⊆ R)
    (hEdges : ∀ {u v}, G.Adj u v → u ∈ B ∨ v ∈ B → H.Adj u v)
    (C : List ↥Bᶜ) (hC : IsCycleList (G.induce Bᶜ) C)
    (hD : IsCycleList H (C.map Subtype.val)) (hR : ∀ v ∈ C.map Subtype.val, v ∈ R)
    (hbd : discBd A = d.cycleImage (C.map Subtype.val))
    (hmarks : ∀ v ∈ boundary G B, v ∈ C.map Subtype.val)
    (x : Fin 4 ↪ S) (rings rails inside : Fin 4 → Set S) (rim : Set S) (fourth : Fin 4)
    (hxrim : range x ⊆ rim) (hxrail : ∀ i, x i ∈ rails i)
    (hsep : ∀ u ∈ S \ Subtype.val '' rim, ∀ v ∉ S, ¬ G.Adj u v)
    (hRconn : ∀ i, ((G.induce S).induce (rings i)).Connected)
    (hPconn : ∀ i, ((G.induce S).induce (rails i)).Connected)
    (hRdis : Pairwise fun i j => Disjoint (rings i) (rings j))
    (hPdis : Pairwise fun i j => Disjoint (rails i) (rails j))
    (hmet : ∀ i j, (rings i ∩ rails j).Nonempty) (hr : ∀ i, rim ⊆ inside i)
    (hinside : ∀ i, inside i ⊆ inside fourth)
    (hboundary : ∀ i, boundary (G.induce S) (inside i) ⊆ rings i)
    (hB : (G.induce B).Connected) (hCer : (G.induce (Subtype.val '' rim)).Connected)
    (hOutside : Bᶜ ⊆ S) (hCollar : ∀ {u v}, u ∈ B → v ∉ B → G.Adj u v → u ∈ S)
    (hInner : inside fourth ∪ rings fourth ⊆ Subtype.val ⁻¹' B)
    (hsurvive : (Subtype.val ⁻¹' B \ inside fourth : Set S).Nonempty) :
    ∃ (P : (G.induce S).Walk (x 0) (x 2)) (Q : (G.induce S).Walk (x 1) (x 3)),
      P.IsPath ∧ Q.IsPath ∧ Disjoint {v | v ∈ P.support} {v | v ∈ Q.support} := by
  classical
  by_contra hn
  apply hNonplanar
  have hHub := annular_no_cross_bridge_hub yu hG x rings rails inside rim fourth hxrim hxrail
    hsep hn hRconn hPconn hRdis hPdis hmet hr hinside hboundary hB hCer hOutside hCollar hInner hsurvive
  have hc₃ : IsKConnected 3 G :=
    ⟨(show 3 < 4 by decide).trans hG.1, fun X Y hX hY hXY h =>
      (show 3 ≤ 4 by decide).trans (hG.2 X Y hX hY hXY h)⟩
  let p (i : Fin C.length) := (C.get i).val
  have hp : Function.Injective p :=
    Subtype.val_injective.comp (List.nodup_iff_injective_get.1 hC.2.1)
  have hpc : (range p).ncard = C.length := by rw [ncard_range_of_injective hp, Nat.card_fin]
  have hdisj : Disjoint B (range p) := Set.disjoint_left.2 (by rintro _ hv ⟨i, rfl⟩; exact (C.get i).2 hv)
  have hsize := boundary_large_of_disjoint hc₃ (Set.nonempty_coe_sort.1 hB.nonempty)
    hdisj (hpc.symm ▸ hC.1)
  exact planar_of_replaced_bridge d hA hd hBridge hEdges C hC hD hR hbd hmarks hsize hHub

end Paper2.HighTangle
