module

public import Paper2.Surfaces.MeshRouting

/-! A compactness argument gives one mesh size for all deletions of a
bounded number of vertices. -/

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph Set Topology Filter

variable {U X : Type} [LinearOrder U] {H : SimpleGraph U}

/-- The closed connected pieces of a template, contained in one compact
carrier. Edge pieces are used in the increasing orientation. -/
structure CompactTemplate (H : SimpleGraph U) (X : Type) [TopologicalSpace X] where
  support : Set X
  compact : IsCompact support
  disc : U → Set X
  lead : U → U → Set X
  disc_connected : ∀ i, IsConnected (disc i) ∧ IsCompact (disc i)
  lead_connected : ∀ ⦃i j⦄, i < j → H.Adj i j →
    IsConnected (lead i j) ∧ IsCompact (lead i j) ∧
      (disc i ∩ lead i j).Nonempty ∧ (disc j ∩ lead i j).Nonempty
  disc_disjoint : Pairwise fun i j => Disjoint (disc i) (disc j)
  lead_clean : ∀ ⦃i j⦄, i < j → H.Adj i j → ∀ k, k ≠ i → k ≠ j → Disjoint (lead i j) (disc k)
  leads_disjoint : ∀ ⦃i j k l⦄, i < j → k < l → H.Adj i j → H.Adj k l → i ≠ k →
    Disjoint (lead i j) (lead k l)
  disc_in_support : ∀ i, disc i ⊆ support
  lead_in_support : ∀ ⦃i j⦄, i < j → H.Adj i j → lead i j ⊆ support

variable [MetricSpace X]

private theorem clearance_from_tuple {b : ℕ} (p : Fin b → X) {K : Set X}
    (hK : IsCompact K) (hd : Disjoint (range p) K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i : Fin b, ∀ x ∈ K, δ ≤ dist (p i) x := by
  have hpos : ∀ z ∈ range p ×ˢ K, 0 < dist z.1 z.2 := by
    rintro ⟨y, x⟩ ⟨hy, hx⟩
    exact dist_pos.mpr (fun he => Set.disjoint_left.mp hd hy (he.symm ▸ hx))
  obtain ⟨δ, hd, hδ⟩ := ((finite_range p).isCompact.prod hK).exists_forall_le'
    continuous_dist.continuousOn hpos
  exact ⟨δ, hd, fun i x hx => hδ (p i, x) ⟨mem_range_self i, hx⟩⟩

/-- Restrict a minor model to an induced graph containing all of its bags. -/
def restrictHostModel {V : Type} {G : SimpleGraph V} {W : Set V}
    (M : MinorModel H G) (hW : ∀ i, M.bag i ⊆ W) : MinorModel H (G.induce W) where
  bag i := Subtype.val ⁻¹' M.bag i
  connected i := by
    let f : G.induce (M.bag i) →g (G.induce W).induce (Subtype.val ⁻¹' M.bag i) :=
      ⟨fun v => ⟨⟨v.val, hW i v.property⟩, v.property⟩, fun h => h⟩
    apply (M.connected i).map f
    rintro ⟨⟨x, _⟩, hx⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  disjoint i j hij := (M.disjoint hij).preimage _
  contact := by
    intro i j h
    obtain ⟨x, hx, y, hy, hxy⟩ := M.contact h
    exact ⟨⟨x, hW i hx⟩, hx, ⟨y, hW j hy⟩, hy, hxy⟩

omit [MetricSpace X] in
private theorem tuple_covers {V : Type} [Finite V] [Nonempty X] (pt : V → X)
    {S : Set V} {b : ℕ} (hS : S.ncard ≤ b) :
    ∃ q : Fin b → X, pt '' S ⊆ range q := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let e : S ≃ Fin S.ncard := Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard S)
  let q (i : Fin b) : X := if hi : i.val < S.ncard then pt (e.symm ⟨i.val, hi⟩) else Classical.arbitrary X
  refine ⟨q, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  let i : Fin S.ncard := e ⟨v, hv⟩
  refine ⟨Fin.castLE hS i, ?_⟩
  change (if hi : i.val < S.ncard then pt (e.symm ⟨i.val, hi⟩) else Classical.arbitrary X) = pt v
  rw [dite_eq_left i.isLt]
  exact congrArg (fun z : S => pt z.val) (e.symm_apply_apply ⟨v, hv⟩)

/-- If a template can be placed away from any prescribed tuple of points,
every sufficiently fine mesh retains its minor after any deletion of the
corresponding size. One threshold works for all deletion sets. -/
theorem ClosedMesh.eventually_minor_after_deletion {J : Type} {I V : J → Type}
    [CompactSpace X] [Nonempty X] [Finite U] [∀ j, Finite (I j)] [∀ j, Finite (V j)]
    {G : ∀ j, SimpleGraph (V j)} {f : Filter J} {ε : J → ℝ} (b : ℕ)
    (M : ∀ j, ClosedMesh (X := X) (I := I j) (G j)) (pt : ∀ j, V j → X)
    (hε : Tendsto ε f (nhds 0))
    (hpt : ∀ j i v, v ∈ (M j).vertices i → pt j v ∈ (M j).carrier i)
    (hd : ∀ j i, ∀ x ∈ (M j).carrier i, ∀ y ∈ (M j).carrier i, dist x y ≤ ε j)
    (hcover : ∀ j, (⋃ i, (M j).carrier i) = univ)
    (hPlace : ∀ p : Fin b → X, ∃ T : CompactTemplate H X, Disjoint (range p) T.support) :
    ∀ᶠ j in f, ∀ S : Set (V j), S.ncard ≤ b → IsMinor H (delete (G j) S) := by
  classical
  choose T hT using hPlace
  choose δ hδ hclear using fun p => clearance_from_tuple p (T p).compact (hT p)
  let O (p : Fin b → X) : Set (Fin b → X) := {q | ∀ i, dist (q i) (p i) < δ p / 2}
  have hO (p : Fin b → X) : IsOpen (O p) := by
    have he : O p = ⋂ i : Fin b, (fun q : Fin b → X => q i) ⁻¹' Metric.ball (p i) (δ p / 2) := by
      ext q
      simp [O, Metric.mem_ball]
    rw [he]
    exact isOpen_iInter_of_finite (fun i => Metric.isOpen_ball.preimage (continuous_apply i))
  have cover : (univ : Set (Fin b → X)) ⊆ ⋃ p, O p := by
    intro p _
    exact mem_iUnion.2 ⟨p, fun i => by rw [_root_.dist_self]; exact half_pos (hδ p)⟩
  obtain ⟨C, hC⟩ := isCompact_univ.elim_finite_subcover O hO cover
  have eventual (p : Fin b → X) : ∀ᶠ j in f, ε j < δ p / 2 ∧
      ∃ N : MinorModel H (G j), ∀ i, N.bag i ⊆ (M j).patch (T p).support := by
    have hM := ClosedMesh.eventually_minor_of_compact_within M pt hε hpt hd hcover
      (T p).disc (T p).lead (T p).disc_connected (T p).lead_connected (T p).disc_disjoint
      (T p).lead_clean (T p).leads_disjoint (T p).disc_in_support (T p).lead_in_support
    filter_upwards [hε.eventually_lt_const (half_pos (hδ p)), hM] with j hj hN
    obtain ⟨N, hN⟩ := hN
    exact ⟨hj, N, fun i => (hN i).2⟩
  filter_upwards [(Filter.eventually_all_finset C).mpr (fun p _ => eventual p)] with j hj
  intro S hS
  obtain ⟨q, hq⟩ := tuple_covers (pt j) hS
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.mp (hC (mem_univ q))
  obtain ⟨hsmall, N, hN⟩ := hj p hp
  refine ⟨restrictHostModel N (W := Sᶜ) (fun i v hv hvs => ?_)⟩
  obtain ⟨k, hk⟩ := hq ⟨v, hvs, rfl⟩
  obtain ⟨x, hx, hdv⟩ := (M j).patch_dist (pt j) (hpt j) (hd j) (hN i hv)
  have hqk : dist (q k) (p k) < δ p / 2 := hqp k
  have hxp := dist_triangle (p k) (q k) x
  rw [_root_.dist_comm (p k) (q k), hk, _root_.dist_comm (pt j v) x] at hxp
  rw [hk] at hqk
  have hmin := hclear p k x hx
  linarith

end Paper2.Surfaces
