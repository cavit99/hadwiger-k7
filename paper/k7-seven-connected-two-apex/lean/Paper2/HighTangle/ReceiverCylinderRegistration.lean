module

public import Paper2.HighTangle.ReceiverCylinderDrawing
public import Paper2.HighTangle.RegisteredBoundary
import GraphMinor.GM06.Section4Subarc
import GraphMinor.GM16.RectangularLines
import GraphMinor.GM16.LineImageEmbedding
import GraphMinor.HP25.GlueTools
import GraphMinor.Surface.PlaneOrientation
import GraphMinor.Surface.PushOff

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.GM16 GraphMinor.HP25 GraphMinor.Surface

private theorem receiver_cross_along_boundary_line {F L : Set ℂ} {a b c d : ℂ}
    (circle : IsOArc F) (line : IsLineWithEnds L a c) (sub : L ⊆ F)
    (hb : b ∈ L \ {a, c}) (hd : d ∈ F) (outside : d ∉ L) : PairsCrossOn F a c b d := by
  obtain ⟨f, g, arcs, hf, h0, h1, cover⟩ := exists_arcs_of_line circle line sub
  have hcomponents : componentsIn (F \ {a, c}) = {f '' Ioo 0 1, g '' Ioo 0 1} := by
    rw [← h0, ← h1]
    exact GM06.componentsIn_sdiff_pair_of_two_arcs arcs cover
  have eq : L \ {a, c} = f '' Ioo 0 1 := by
    rw [← hf, ← h0, ← h1]
    ext z
    constructor
    · rintro ⟨⟨t, rfl⟩, ht⟩
      exact ⟨t, ⟨bot_lt_iff_ne_bot.2 (fun h => ht (Or.inl (congrArg f h))),
        lt_top_iff_ne_top.2 (fun h => ht (Or.inr (congrArg f h)))⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨mem_range_self t, fun h => h.elim (fun he => ht.1.ne' (arcs.1.2 he))
        (fun he => ht.2.ne (arcs.1.2 he))⟩
  have inComponents : L \ {a, c} ∈ componentsIn (F \ {a, c}) := by rw [hcomponents, eq]; simp
  obtain ⟨z, _, hz⟩ := inComponents
  have hcomponent : connectedComponentIn (F \ {a, c}) b = L \ {a, c} :=
    (connectedComponentIn_eq (hz.symm ▸ hb)).symm.trans hz
  have an : a ≠ c := by
    intro h
    exact (show (0 : unitInterval) ≠ 1 from zero_ne_one) (arcs.1.2 (h0.trans (h.trans h1.symm)))
  have ba : b ≠ a := fun h => hb.2 (Or.inl h)
  have bc : b ≠ c := fun h => hb.2 (Or.inr h)
  have aL : a ∈ L := hf ▸ (show a ∈ range f from ⟨0, h0⟩)
  have cL : c ∈ L := hf ▸ (show c ∈ range f from ⟨1, h1⟩)
  have da : d ≠ a := fun h => outside (h.symm ▸ aL)
  have dc : d ≠ c := fun h => outside (h.symm ▸ cL)
  have db : d ≠ b := fun h => outside (h.symm ▸ hb.1)
  refine ⟨sub aL, sub hb.1, sub cL, hd, an, db.symm, ba.symm, da.symm,
    bc.symm, dc.symm, ?_⟩
  intro h
  have dmem : d ∈ F \ {a, c} := ⟨hd, fun h => h.elim da dc⟩
  exact outside ((hcomponent ▸ (h.symm ▸ mem_connectedComponentIn dmem) : d ∈ L \ {a, c})).1

noncomputable def receiverCylinderToePoint (r : ℕ) {q : ℕ} (i : Fin q) : ℂ :=
  receiverComplexCoordinates (rectangularGridPoint (receiverCylinderToe r i))

/-- The regularly spaced toe points on the reference top side have their
literal index order around the disc. -/
theorem receiver_cylinder_toe_alternation (r k : ℕ) (i j l : Fin (k + 3))
    (hi : 0 < i) (hij : i < j) (hjl : j < l) :
    PairsCrossOn (discBd (receiverCylinderOuter r (k + 3)))
      (receiverCylinderToePoint r (0 : Fin (k + 3))) (receiverCylinderToePoint r j)
      (receiverCylinderToePoint r i) (receiverCylinderToePoint r l) := by
  let q := k + 3
  let A := receiverCylinderOuter r q
  let x (i : Fin q) : ℝ := (r + 2 * i.val + 1 : ℕ)
  let y : ℝ := 2 * r + 3
  let p (i : Fin q) := receiverCylinderToePoint r i
  have coordinates (i : Fin q) : p i = receiverComplexCoordinates (x i, y) := by
    change receiverComplexCoordinates (((r + 2 * i.val + 1 : ℕ) : ℝ), ((2 * r + 3 : ℕ) : ℝ)) = _
    dsimp only [x, y]
    push_cast
    rfl
  have order : StrictMono x := by
    intro a b hab
    have h : a.val < b.val := hab
    unfold x
    exact_mod_cast (show r + 2 * a.val + 1 < r + 2 * b.val + 1 by omega)
  have inj : Function.Injective p := by
    intro a b eq
    exact order.injective (congrArg Prod.fst (receiverComplexCoordinates.injective
      ((coordinates a).symm.trans (eq.trans (coordinates b)))))
  have bounds (i : Fin q) : x i ∈ Icc (0 : ℝ) (2 * r + 2 * q + 3) := by
    have h := i.isLt
    exact ⟨by unfold x; positivity, by unfold x; exact_mod_cast (show r + 2 * i.val + 1 ≤ _ by omega)⟩
  have disc : IsClosedDisc A ∧ discBd A = frontier A :=
    isClosedDisc_rect (by positivity : (0 : ℝ) < 2 * r + 2 * q + 3)
    (by positivity : (0 : ℝ) < 2 * r + 3)
  let L := receiverComplexCoordinates '' (Icc (x 0) (x j) ×ˢ {y})
  have line : IsLineWithEnds L (p 0) (p j) := by
    rw [coordinates 0, coordinates j]
    exact isLineWithEnds_image_embedding receiverComplexCoordinates.isEmbedding
      (horizontal_interval_isLine (order (hi.trans hij)) y)
  have sub : L ⊆ discBd A := by
    rintro z ⟨w, hw, rfl⟩
    have hz : (receiverComplexCoordinates w).re ∈ Icc (0 : ℝ) (2 * r + 2 * q + 3) :=
      ⟨(bounds 0).1.trans hw.1.1, hw.1.2.trans (bounds j).2⟩
    exact disc.2.symm ▸ top_subset_frontier_rect hz hw.2 (by positivity)
  have hiL : p i ∈ L \ {p 0, p j} := by
    refine ⟨⟨(x i, y), ⟨⟨(order hi).le, (order hij).le⟩, rfl⟩, (coordinates i).symm⟩, ?_⟩
    exact fun h => h.elim (fun eq => hi.ne' (inj eq)) (fun eq => hij.ne (inj eq))
  have outside : p l ∉ L := by
    rintro ⟨w, hw, he⟩
    have eq := congrArg Prod.fst (receiverComplexCoordinates.injective (he.trans (coordinates l)))
    change w.1 = x l at eq
    have le : w.1 ≤ x j := hw.1.2
    rw [eq] at le
    exact (order hjl).not_ge le
  exact receiver_cross_along_boundary_line disc.1.isOArc_discBd line sub hiL
    (disc.2.symm ▸ receiver_cylinder_toe_on_rim r q l) outside

/-- Move the reference cylinder into an arbitrary old toe disc. The
whole-disc map sends each toe to its cyclically registered old point and
preserves every literal line, so it preserves the ring and rail traces. -/
theorem receiver_cylinder_place_in_disc {r k : ℕ} {H : SimpleGraph (ReceiverCylinderVertex r (k + 3))}
    {X : Set (ReceiverCylinderVertex r (k + 3))} (d : PlaneEmbedding H X)
    (points : ∀ i, d.pt (receiverCylinderToe r i) = receiverCylinderToePoint r i)
    (within : d.U ⊆ interior (receiverCylinderOuter r (k + 3)) ∪
      range (receiverCylinderToePoint r (q := k + 3)))
    {B : Set ℂ} (hB : IsClosedDisc B) (toe : Fin (k + 3) ↪ ℂ) (hToe : ∀ i, toe i ∈ discBd B)
    (ordered : ∀ i j l, 0 < i → i < j → j < l → PairsCrossOn (discBd B) (toe 0) (toe j) (toe i) (toe l)) :
    ∃ (moved : PlaneEmbedding H X) (f : ℂ → ℂ),
      ContinuousOn f (receiverCylinderOuter r (k + 3)) ∧ InjOn f (receiverCylinderOuter r (k + 3)) ∧
      MapsTo f (receiverCylinderOuter r (k + 3)) B ∧
      moved.pt = f ∘ d.pt ∧ (∀ u v, moved.line u v = f '' d.line u v) ∧
      (∀ i, moved.pt (receiverCylinderToe r i) = toe i) ∧ moved.U ⊆ interior B ∪ range toe := by
  let A := receiverCylinderOuter r (k + 3)
  have disc : IsClosedDisc A ∧ discBd A = frontier A :=
    isClosedDisc_rect (by positivity : (0 : ℝ) < 2 * r + 2 * ((k + 3 : ℕ) : ℝ) + 3)
    (by positivity : (0 : ℝ) < 2 * r + 3)
  have hA : IsClosedDisc A := disc.1
  have toeA (i : Fin (k + 3)) : receiverCylinderToePoint r i ∈ discBd A :=
    disc.2.symm ▸ receiver_cylinder_toe_on_rim r (k + 3) i
  let source : Fin (k + 3) ↪ ℂ := ⟨receiverCylinderToePoint r, by
    intro i j he
    have same : rectangularGridPoint (receiverCylinderToe r i) = rectangularGridPoint (receiverCylinderToe r j) :=
      receiverComplexCoordinates.injective he
    have eq := congrArg Prod.fst same
    change ((r + 2 * i.val + 1 : ℕ) : ℝ) = ((r + 2 * j.val + 1 : ℕ) : ℝ) at eq
    have hx : r + 2 * i.val + 1 = r + 2 * j.val + 1 := by exact_mod_cast eq
    exact Fin.ext (by omega)⟩
  obtain ⟨α⟩ := hA.isOArc_discBd
  obtain ⟨β⟩ := hB.isOArc_discBd
  obtain ⟨α, s, hα₀, hs, hs₀, hα⟩ := chart_of_registered_boundary α source toeA
    (fun i j l => receiver_cylinder_toe_alternation r k i j l)
  obtain ⟨β, t, hβ₀, ht, ht₀, hβ⟩ := chart_of_registered_boundary β toe hToe ordered
  obtain ⟨σ, hσ₀, hσ⟩ := circle_match_ordered s t hs ht hs₀ ht₀
  let θ := α.symm.trans (σ.trans β)
  obtain ⟨f, continuous, injective, maps, boundary⟩ := extend_disc_boundary_homeo hA hB θ
  have aligned (i : Fin (k + 3)) : f (receiverCylinderToePoint r i) = toe i := by
    cases i using Fin.cases with
    | zero =>
      have h := boundary (α 1)
      change f (α 1).val = (β (σ (α.symm (α 1)))).val at h
      rwa [α.symm_apply_apply, hσ₀, hα₀, hβ₀] at h
    | succ i =>
      have h := boundary (α (ee (s i)))
      change f (α (ee (s i))).val = (β (σ (α.symm (α (ee (s i)))))).val at h
      rwa [α.symm_apply_apply, hσ, hα, hβ] at h
  have inDisc : d.U ⊆ A := within.trans (union_subset interior_subset (by
    rintro _ ⟨i, rfl⟩
    exact discBd_subset A (toeA i)))
  have interiorMaps : MapsTo f (interior A) (interior B) := by
    have frontB : frontier B = discBd B :=
      (GraphMinor.Surface.subBd_eq_frontier B).symm.trans (subBd_eq_discBd_complex hB)
    intro x hx
    by_contra hn
    let z : discBd B := ⟨f x, frontB ▸ (show f x ∈ frontier B from
      ⟨subset_closure (maps (interior_subset hx)), hn⟩)⟩
    let y := θ.symm z
    have eq : f y.val = f x := (boundary y).trans (congrArg Subtype.val (θ.apply_symm_apply z))
    have hy := injective (discBd_subset A y.property) (interior_subset hx) eq
    have hfront : y.val ∈ frontier A := disc.2 ▸ y.property
    exact hfront.2 (hy.symm ▸ hx)
  let moved : PlaneEmbedding H X := {
    pt := f ∘ d.pt
    line := fun u v => f '' d.line u v
    finite := d.finite
    injOn := fun u hu v hv e =>
      d.injOn hu hv (injective (inDisc (d.pt_mem_U hu)) (inDisc (d.pt_mem_U hv)) e)
    line_comm := fun u v => congrArg (fun Z => f '' Z) (d.line_comm u v)
    isLine := by
      intro u hu v hv e
      have within := (d.line_subset_U hu hv e).trans inDisc
      exact isLineWithEnds_image (d.isLine u hu v hv e) (continuous.mono within) (injective.mono within)
    inter := by
      intro u hu v hv a ha b hb e e' hne z hz
      obtain ⟨x, hx, eq⟩ := hz.1
      obtain ⟨y, hy, eq'⟩ := hz.2
      have xy := injective (inDisc (d.line_subset_U hu hv e hx))
        (inDisc (d.line_subset_U ha hb e' hy)) (eq.trans eq'.symm)
      obtain ⟨w, hw, eqw⟩ := d.inter u hu v hv a ha b hb e e' hne ⟨hx, xy.symm ▸ hy⟩
      exact ⟨w, hw, (congrArg f eqw).trans eq⟩
    avoid := by
      intro u hu v hv e w hw hz
      obtain ⟨x, hx, eq⟩ := hz
      have same := injective (inDisc (d.line_subset_U hu hv e hx)) (inDisc (d.pt_mem_U hw)) eq
      exact d.avoid u hu v hv e w hw (same ▸ hx) }
  have image : moved.U = f '' d.U := by
    dsimp only [moved, PlaneEmbedding.U]
    rw [image_union, image_image]
    simp only [image_iUnion, Function.comp_def]
  refine ⟨moved, f, continuous, injective, maps, rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro i
    change f (d.pt (receiverCylinderToe r i)) = _
    rw [points, aligned]
  · rw [image]
    rintro _ ⟨x, hx, rfl⟩
    rcases within hx with h | ⟨i, rfl⟩
    · exact Or.inl (interiorMaps h)
    · exact Or.inr ⟨i, (aligned i).symm⟩

end Paper2.HighTangle
