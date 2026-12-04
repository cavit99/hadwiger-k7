module

public import Paper2.ExtKNTW18Nest.PinchedAnnulus

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18

/-- If the old cut retains no ring edge, a point where its disc meets
the enclosing ring is a vertex of that ring on the old frontier. -/
theorem annular_contact_is_ring_vertex {V E : Type} {G C : Graph V E}
    (Γ : GraphDrawing G EuclideanPlane) (hC : C ≤ G) {D R : Set EuclideanPlane}
    (hD : IsClosedDisc D) (hR : IsClosedDisc R) (hDR : D ⊆ R)
    (hbd : discBd R = graphDrawingSubgraphU Γ C) (hN : IsNormal Γ D)
    (hno : ∀ e ∈ E(C), ¬ graphDrawingEdgeSet Γ e ⊆ D)
    {x : EuclideanPlane} (hx : x ∈ D ∩ discBd R) :
    ∃ v ∈ V(C), vertexPt Γ v = x ∧ x ∈ discBd D := by
  have hxi : x ∉ interior D := fun h =>
    (interior_eq_discInt_plane hR ▸ interior_mono hDR h).2 hx.2
  have hxf : x ∈ frontier D := hD.isCompact.isClosed.frontier_eq.symm ▸ ⟨hx.1, hxi⟩
  rcases mem_subgraphU_cases Γ hC (hbd ▸ hx.2) with ⟨v, hv, hvx⟩ | ⟨e, he, hxe, _⟩
  · exact ⟨v, hv, hvx.symm, frontier_eq_discBd_plane hD ▸ hxf⟩
  · have hE := hN e (hC.edgeSet_mono he) ⟨x, hxe, hxf⟩
    exact (hno e he (hE.trans hD.isCompact.isClosed.frontier_subset)).elim

private theorem range_punctured_tail {A : Type} {n : ℕ} (t : Fin (n + 1) → A)
    (ht : Function.Injective t) :
    range (t ∘ Fin.succ) = range t \ {t 0} := by
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨mem_range_self _, fun h => (Fin.succ_ne_zero _) (ht h)⟩
  · rintro ⟨⟨i, rfl⟩, hi⟩
    refine Fin.cases ?_ (fun j => ?_) i hi
    · exact fun h => (h rfl).elim
    · exact fun _ => mem_range_self _

private theorem lift_bank_array {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y]
    {f : Y → T} {C : Set T} (e : (f ⁻¹' C : Set Y) ≃ₜ C) (hf : ∀ z, (e z).1 = f z.1)
    {n : ℕ} (t : Fin n → T) (ht : Function.Injective t) (hC : range t ⊆ C) :
    ∃ s : Fin n → Y, Function.Injective s ∧ (∀ i, f (s i) = t i) ∧ range s = f ⁻¹' range t := by
  let v (i : Fin n) := e.symm ⟨t i, hC (mem_range_self i)⟩
  let s (i : Fin n) := (v i).1
  have hs (i : Fin n) : f (s i) = t i :=
    (hf (v i)).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  refine ⟨s, fun i j h => ht ((hs i).symm.trans ((congrArg f h).trans (hs j))), hs, ?_⟩
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (hs i).symm⟩
  · change f y ∈ range t → _
    rintro ⟨i, hi⟩
    have hy : y ∈ f ⁻¹' C := hC ⟨i, hi⟩
    have he : v i = ⟨y, hy⟩ := e.injective (Subtype.ext
      ((hf (v i)).trans ((hs i).trans (hi.trans (hf ⟨y, hy⟩).symm))))
    exact ⟨i, congrArg Subtype.val he⟩

private theorem neg_succ_eq_rev_succ {n : ℕ} (j : Fin n) :
    -j.succ = j.rev.succ := by
  apply Fin.ext
  rw [Fin.val_neg', Fin.val_succ, Fin.val_succ, Fin.val_rev, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem annular_tail_orient {A : Type} {n : ℕ} (t : Fin (n + 1) → A)
    (σ : Fin n → Fin n) (hσ : σ = id ∨ σ = Fin.rev) :
    ∃ e : Bool, ∀ i : Fin n, t (σ i).succ = t (if e then -i.succ else i.succ) := by
  rcases hσ with rfl | rfl
  · exact ⟨false, fun _ => rfl⟩
  · exact ⟨true, fun i => by simp [neg_succ_eq_rev_succ i]⟩

private theorem bank_range_orient {A : Type} {n : ℕ} (t : Fin n → A)
    (σ : Fin n → Fin n) (hσ : σ = id ∨ σ = Fin.rev) :
    Function.Injective σ ∧ range (t ∘ σ) = range t := by
  rcases hσ with rfl | rfl
  · exact ⟨Function.injective_id, rfl⟩
  · exact ⟨Fin.rev_injective, Fin.rev_surjective.range_comp _⟩

/-- Read the whole pinched boundary from the two original finite cuff orders.
The old bank has both contact copies and the outer bank starts at its single
added endpoint. Reversing a punctured bank negates its original cyclic indices. -/
theorem OpenedPinchedAnnulus.complete_bank_orders {T Y : Type}
    [TopologicalSpace T] [T2Space T] [TopologicalSpace Y]
    {M : Drawing T} {D R : Set T} {x : T} (W : OpenedPinchedAnnulus M D R x)
    (hD : IsClosedDisc D) (φ : Circle ≃ₜ discBd D) (ψ : Circle ≃ₜ discBd R)
    (ζ : Circle ≃ₜ bd Y) {Ω : CyclicPerm Y}
    (hag : SetAgreesWithOArcHomeo (fun z : Y => {z}) Ω _ ζ)
    (hbar : Ω.bar = W.drawing.V ∩ bd Y)
    {p q : ℕ} (t : Fin (p + 1) → Circle) (r : Fin (q + 1) → Circle)
    (ht₀ : (φ (t 0)).1 = x) (hr₀ : (ψ (r 0)).1 = x)
    (ht : StrictMono (fun i => (t 0).angleDiff (t i)))
    (hr : StrictMono (fun i => (r 0).angleDiff (r i)))
    (htV : range (fun i => (φ (t i)).1) = discBd D ∩ M.V)
    (hrV : range (fun i => (ψ (r i)).1) = discBd R ∩ M.V) :
    ∃ (ss : Fin (p + 2) → Y) (rr : Fin (q + 1) → Y) (oldReverse outerReverse : Bool),
      Function.Injective ss ∧ Function.Injective rr ∧
      Disjoint (range ss) (range rr) ∧ Ω.bar = range ss ∪ range rr ∧
      ss 0 = W.firstOld ∧ ss (Fin.last (p + 1)) = W.lastOld ∧ rr 0 = W.firstNew ∧
      (∀ j : Fin (p + 1), W.projection (ss j.castSucc) =
        (φ (t (if oldReverse then -j else j))).1) ∧
      (∀ j : Fin (q + 1), j ≠ 0 → W.projection (rr j) =
        (ψ (r (if outerReverse then -j else j))).1) ∧
      (∀ {i j u v}, i < j → v < u → Ω.Crosses (rr i) (ss u) (rr j) (ss v)) ∧
      ∀ {i u v w}, u < v → v < w → Ω.Crosses (ss u) (ss w) (rr i) (ss v) := by
  let f := W.projection
  let t₁ (i : Fin (p + 1)) := (φ (t i)).1
  let r₁ (i : Fin (q + 1)) := (ψ (r i)).1
  have hti : Function.Injective t :=
    fun i j h => ht.injective (congrArg (t 0).angleDiff h)
  have hri : Function.Injective r :=
    fun i j h => hr.injective (congrArg (r 0).angleDiff h)
  have hti₁ : Function.Injective t₁ := fun _ _ h => hti (φ.injective (Subtype.ext h))
  have hri₁ : Function.Injective r₁ := fun _ _ h => hri (ψ.injective (Subtype.ext h))
  have htx : range (t₁ ∘ Fin.succ) = (discBd D ∩ M.V) \ {x} := by
    rw [range_punctured_tail t₁ hti₁, show range t₁ = _ from htV, show t₁ 0 = x from ht₀]
  have hrx : range (r₁ ∘ Fin.succ) = discBd W.outerCap ∩ M.V := by
    rw [range_punctured_tail r₁ hri₁, show range r₁ = _ from hrV, show r₁ 0 = x from hr₀,
      W.outerVertices]
  have hxDM : x ∈ discBd D ∩ M.V := htV ▸
    (show x ∈ range (fun i => (φ (t i)).1) from ⟨0, ht₀⟩)
  obtain ⟨s, hsi, hsf, hsR⟩ := lift_bank_array W.punctured_inner W.punctured_inner_projection
    (t₁ ∘ Fin.succ) (hti₁.comp (Fin.succ_injective _)) (htx ▸ fun _ h => ⟨h.1.1, h.2⟩)
  obtain ⟨w, hwi, hwf, hwR⟩ := lift_bank_array W.punctured_outer W.punctured_outer_projection
    (r₁ ∘ Fin.succ) (hri₁.comp (Fin.succ_injective _)) (hrx ▸ fun _ h =>
      ⟨h.1, fun he => W.outerEnd_not_mem (he ▸ M.V_subset_U h.2)⟩)
  have hboundary : Ω.bar = f ⁻¹' (discBd D ∩ M.V) ∪ f ⁻¹' (discBd W.outerCap ∩ M.V) ∪ {W.firstNew} :=
    hbar.trans W.boundary_vertices
  have hsΩ (i) : s i ∈ Ω.bar := by
    rw [hboundary]
    have h := htx ▸ hsR ▸ mem_range_self i
    exact Or.inl (Or.inl h.1)
  have hwΩ (i) : w i ∈ Ω.bar := by
    rw [hboundary]
    have h := hrx ▸ hwR ▸ mem_range_self i
    exact Or.inl (Or.inr h)
  have hts (i : Fin p) : t i.succ ≠ t 0 := fun he => Fin.succ_ne_zero i (hti he)
  have hrs (i : Fin q) : r i.succ ≠ r 0 := fun he => Fin.succ_ne_zero i (hri he)
  obtain ⟨σ, τ, hσ, hτ, hC₁, hC₂⟩ := W.finite_bank_orders hD φ ψ ζ hag hbar hxDM.2
    _ _ ht₀ hr₀ s w hsΩ hwΩ (t ∘ Fin.succ) (r ∘ Fin.succ) hts hrs hsf hwf
    (fun i => (hrV ▸ mem_range_self i.succ : (ψ (r i.succ)).1 ∈ discBd R ∩ M.V).2)
    (fun i j hij => ht (Fin.succ_lt_succ_iff.mpr hij))
    (fun i j hij => hr (Fin.succ_lt_succ_iff.mpr hij))
  let ss : Fin (p + 2) → Y := Fin.cons W.firstOld (Fin.snoc (s ∘ σ) W.lastOld)
  let rr : Fin (q + 1) → Y := Fin.cons W.firstNew (w ∘ τ)
  obtain ⟨hσi, hσR⟩ := bank_range_orient s σ hσ
  obtain ⟨hτi, hτR⟩ := bank_range_orient w τ hτ
  obtain ⟨e, he⟩ := annular_tail_orient t σ hσ
  obtain ⟨g, hg⟩ := annular_tail_orient r τ hτ
  have hsx : ∀ y ∈ range (s ∘ σ), f y ≠ x := by
    intro y hy
    have h : y ∈ f ⁻¹' ((discBd D ∩ M.V) \ {x}) := htx ▸ hsR ▸ hσR ▸ hy
    exact h.2
  have hwx : ∀ y ∈ range (w ∘ τ), f y ∈ discBd W.outerCap ∩ M.V := by
    intro y hy
    exact (hrx ▸ hwR ▸ hτR ▸ hy : y ∈ f ⁻¹' (discBd W.outerCap ∩ M.V))
  have hOld : W.firstOld ≠ W.lastOld := fun heq =>
    disjoint_left.mp W.disjoint_banks W.line_firstBank.left_mem (heq.symm ▸ W.line_lastBank.left_mem)
  have hsI : Function.Injective ss := by
    apply Fin.cons_injective_of_injective
    · rw [Fin.range_snoc]
      rintro (hh | hh)
      · exact hOld hh
      · exact hsx _ hh W.firstOld_projection
    · exact Fin.snoc_injective_of_injective (hsi.comp hσi) (fun h => hsx _ h W.lastOld_projection)
  have hrI : Function.Injective rr := Fin.cons_injective_of_injective
    (fun h => W.outerEnd_not_mem (W.firstNew_projection ▸ M.V_subset_U (hwx _ h).2))
    (hwi.comp hτi)
  have hsrR : range ss = f ⁻¹' (discBd D ∩ M.V) := by
    rw [show range ss = insert W.firstOld (insert W.lastOld (range (s ∘ σ))) by
      simp only [ss, Fin.range_cons, Fin.range_snoc], hσR, hsR, htx]
    ext y
    constructor
    · rintro (rfl | rfl | hy)
      · change f W.firstOld ∈ discBd D ∩ M.V
        exact (show f W.firstOld = x from W.firstOld_projection).symm ▸ hxDM
      · change f W.lastOld ∈ discBd D ∩ M.V
        exact (show f W.lastOld = x from W.lastOld_projection).symm ▸ hxDM
      · exact hy.1
    · intro hy
      by_cases heq : f y = x
      · have h := (W.contact_fiber ▸ (show y ∈ f ⁻¹' {x} from heq) : y ∈ ({W.firstOld, W.lastOld} : Set Y))
        exact h.elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr ⟨hy, heq⟩)
  have hrrR : range rr = insert W.firstNew (f ⁻¹' (discBd W.outerCap ∩ M.V)) := by
    simp only [rr, Fin.range_cons, hτR, hwR, hrx, f]
  have hsep : Disjoint (range ss) (range rr) := by
    rw [hsrR, hrrR]
    refine disjoint_left.mpr ?_
    rintro y hy (rfl | h)
    · exact W.outerEnd_not_mem (W.firstNew_projection ▸ M.V_subset_U hy.2)
    · exact disjoint_left.mp W.disjoint_caps (discBd_subset _ hy.1) (discBd_subset _ h.1)
  have hjoin : Ω.bar = range ss ∪ range rr := by
    rw [hboundary, hsrR, hrrR]
    ext y
    simp only [mem_union, mem_singleton_iff, mem_insert_iff]
    tauto
  refine ⟨ss, rr, e, g, hsI, hrI, hsep, hjoin, by simp [ss], by simp [ss], by simp [rr],
    ?_, ?_, hC₁, hC₂⟩
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [ss] using W.firstOld_projection.trans ht₀.symm
    · have heq : (k.succ : Fin (p + 1)).castSucc = k.castSucc.succ := rfl
      rw [heq]
      simp only [ss, Fin.cons_succ, Fin.snoc_castSucc, Function.comp_apply]
      exact (hsf (σ k)).trans (congrArg (fun v : Circle => (φ v).1) (he k))
  · intro j
    refine Fin.cases (fun h => (h rfl).elim) (fun k _ => ?_) j
    simp only [rr, Fin.cons_succ, Function.comp_apply]
    exact (hwf (τ k)).trans (congrArg (fun v : Circle => (ψ v).1) (hg k))

end Paper2.ExtKNTW18Nest
