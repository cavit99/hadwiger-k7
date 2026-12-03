module

public import Paper2.ExtDT2014.ClosedNormalCircuit
import GraphMinor.GM11.Section64
import GraphMinor.GM17.CellPartitionChord
import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

namespace Paper2.ExtDT2014

open Set Topology GraphMinor GraphMinor.GM10 GraphMinor.GM11 GraphMinor.GM17 GraphMinor.Surface

variable {V E Z : Type} {G : Hypergraph V E} [TopologicalSpace Z] [T2Space Z]

omit [T2Space Z] in
/-- Choose cell points before considering any circuit. In a two-node internal
cell the point lies on the gap retained as an edge of the skeleton. -/
theorem exists_cell_points_on_retained_gaps (π : Portrayal G)
    (cap : GM19.IsCappedSurface π.S Z) {D : Drawing Z}
    (hgap : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty → ∀ u ∈ tilde c, ∀ v ∈ tilde c, u ≠ v →
      ∃! L, π.Γ.IsGap c L u v ∧ cap.emb '' (L \ π.Γ.N) ∈ D.E) :
    ∃ point : Set π.S → π.S, (∀ c ∈ π.Γ.C, point c ∈ c) ∧
      ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty → (tilde c).ncard = 2 →
        ∀ L u v, π.Γ.IsGap c L u v → cap.emb '' (L \ π.Γ.N) ∈ D.E → point c ∈ L := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  let : ConnectedSpace π.S := π.connected
  have hx (c : Set π.S) (hc : c ∈ π.Γ.C) : ∃ x ∈ c,
      ¬ (c ∩ bd π.S).Nonempty → (tilde c).ncard = 2 →
        ∀ L u v, π.Γ.IsGap c L u v → cap.emb '' (L \ π.Γ.N) ∈ D.E → x ∈ L := by
    by_cases h : ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 2
    · obtain ⟨a, b, hab, hEnds⟩ := ncard_eq_two.mp h.2
      obtain ⟨L, ⟨hL, hLD⟩, hUnique⟩ := hgap c hc h.1 a
        (hEnds ▸ mem_insert _ _) b (hEnds ▸ mem_insert_of_mem _ rfl) hab
      obtain ⟨x, hx⟩ := line_inner_nonempty hL.2.1
      refine ⟨x, hL.mem_cell hx.1 (fun h => hx.2 (Or.inl h)) (fun h => hx.2 (Or.inr h)),
        fun _ _ M u v hM hMD => ?_⟩
      have hPair : ({u, v} : Set π.S) = {a, b} :=
        eq_of_subset_of_ncard_le (hEnds ▸ pair_subset hM.left_mem_tilde hM.right_mem_tilde)
          (by rw [ncard_pair hab, ncard_pair hM.2.1.ne']) ((finite_singleton b).insert a)
      rcases pair_eq_pair_iff.mp hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hUnique M ⟨hM, hMD⟩).symm ▸ hx.1
      · exact (hUnique M ⟨hM.symm, hMD⟩).symm ▸ hx.1
    · obtain ⟨x, hxc⟩ := (π.Γ.cell_isPathConnected hc).nonempty
      exact ⟨x, hxc, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
  choose! point hp hside using hx
  exact ⟨point, hp, hside⟩

/-- Short circuits avoiding the cuff faces have small discs for one fixed
choice of cell representatives, even on a portrayal with cuffs. Only
internal triangular faces visited by the circuit contribute extra nodes
to the separator used to transport smallness. -/
theorem exists_small_discs_away_from_cuff_faces
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r m : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T) (hw : π.warp ≤ p)
    (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (cap : GM19.IsCappedSurface π.S Z) {D K : Drawing Z}
    (hDV : D.V = cap.emb '' π.Γ.N) (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    (hcell : ∀ c ∈ π.Γ.C, 2 ≤ (tilde c).ncard)
    (hedges : ∀ f ∈ D.E, ∃ c L u v, π.Γ.IsGap c L u v ∧ ¬ (c ∩ bd π.S).Nonempty ∧
      f = cap.emb '' (L \ π.Γ.N))
    (hgap : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty → ∀ u ∈ tilde c, ∀ v ∈ tilde c, u ≠ v →
      ∃! L, π.Γ.IsGap c L u v ∧ cap.emb '' (L \ π.Γ.N) ∈ D.E)
    (htri : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty → 3 ≤ (tilde c).ncard →
      cap.emb '' discInt (closure c) ∈ D.R)
    (f : cuffs π.S → D.R)
    (hpart : ∀ Θ, discInt (portrayalPartDisc π cap (.inr Θ)) ⊆ (f Θ).val)
    (hm : m ≤ r) (hbudget : 4 * m + 4 * m * p < θ) :
    ∃ point : Set π.S → π.S, (∀ c ∈ π.Γ.C, point c ∈ c) ∧
      ∀ C : Drawing Z, C.IsCircuit → C.IsSubdrawing K → C.length < 2 * m →
        (∀ Θ, Disjoint C.V (f Θ).val) →
        ∃ Δ : Set Z, IsClosedDisc Δ ∧ discBd Δ = C.U ∧
          IsSmallWrt T (portrayalGraphAt π (cap.emb ∘ point) Δ) ∧
          ∀ Θ ∈ cuffs π.S, Disjoint Δ (cap.cuffDisc Θ) := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  let : ConnectedSpace π.S := π.connected
  let : ConnectedSpace Z := cap.connected
  let : LocallyConnectedSpace Z := IsClosedSurface.locallyConnectedSpace cap.isClosedSurface
  obtain ⟨point, hp, hside⟩ := exists_cell_points_on_retained_gaps π cap hgap
  let I := {c ∈ π.Γ.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 2}
  let P := cap.emb '' (point '' I)
  have hP : IsClosed P := (((π.Γ.finite_cells.subset (sep_subset _ _ : I ⊆ π.Γ.C)).image _).image _).isClosed
  have hcontact {c : Set π.S} (hc : c ∈ π.Γ.C) {z : Z}
      (hz : z ∈ P ∩ (cap.emb '' closure c)) : c ∈ I ∧ z = cap.emb (point c) := by
    obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := hz.1
    have hbc := cap.isEmbedding.injective.mem_set_image.mp hz.2
    have hbn := (π.Γ.cell_subset_diff hb.1 (hp b hb.1)).2
    have h := π.Γ.cell_eq_of_mem hb.1 hc (hp b hb.1)
      (π.Γ.closure_cell_diff_N hc ▸ ⟨hbc, hbn⟩)
    subst b
    exact ⟨hb, rfl⟩
  refine ⟨point, hp, ?_⟩
  intro C hC hCK hl havoid
  obtain ⟨hsub, hborder⟩ := radial_trace_away_from_cuff_faces π cap hDV hK hCK hedges f hpart havoid
  obtain ⟨e, F, heF, hF, hn, hcount, hfix, hfixP⟩ :=
    exists_closed_normal_curve_preserving π.isSurface cap π.Γ hDV hK hC hCK hcell
      (fun c hc hi u hu v hv hne => (hgap c hc hi u hu v hv hne).exists) htri hP
      (fun c hc hi L u v hL hLD htwo z hz =>
        (hcontact hc hz).2 ▸ mem_image_of_mem _ (hside c hc hi htwo L u v hL hLD))
      (fun c hc _ hthree z hz => by
        have := (hcontact hc hz).1.2.2
        omega)
      hsub hborder
  let J := {c ∈ π.Γ.C | ¬ (c ∩ bd π.S).Nonempty ∧ 3 ≤ (tilde c).ncard ∧
    ¬ C.U ∩ (cap.emb '' closure c) ⊆ D.V}
  let s := (π.Γ.finite_cells.subset (sep_subset _ _ : J ⊆ π.Γ.C)).toFinset
  have hs (c : Set π.S) : c ∈ s ↔ c ∈ J := Set.Finite.mem_toFinset _
  have hhit (c : Set π.S) (hc : c ∈ J) :
      ∃ v ∈ C.V \ D.V, v ∈ cap.emb '' discInt (closure c) := by
    let B := cap.emb '' closure c
    let R := cap.emb '' discInt (closure c)
    have hB : IsClosedDisc B := image_emb_disc cap.isEmbedding (π.Γ.isClosedDisc_closure_cell hc.1)
    have hR : R ∈ D.R := htri c hc.1 hc.2.1 hc.2.2.1
    have hEq : discInt B = R := by
      rw [discInt, discBd_image cap.isEmbedding, show B = _ from rfl, ← image_sdiff cap.isEmbedding.injective]
      rfl
    have hBd : discBd B ⊆ D.U := by
      have hcl : closure R = B := by
        rw [← hEq, GM19.closure_discInt hB]
      intro z hz
      exact (closure_region_subset hR (hcl.symm ▸ Surface.discBd_subset _ hz)).resolve_left
        (fun h => (hEq.symm ▸ h : z ∈ discInt B).2 hz)
    obtain ⟨z, ⟨hzU, hzB⟩, hzV⟩ := not_subset.mp hc.2.2.2
    have hzR : z ∈ R := hEq ▸
      (show z ∈ discInt B from ⟨hzB, fun hb =>
        hzV (radial_inter ⟨hK.1, hK.2.1⟩ ▸ (show z ∈ D.U ∩ K.U from ⟨hBd hb, hCK.U_subset hzU⟩))⟩)
    have hn : ¬ Disjoint C.V R := fun h =>
      disjoint_left.mp (radial_subdrawing_disjoint_region_of_disjoint_vertices cap.isClosedSurface hK hCK hR h) hzU hzR
    obtain ⟨v, hvC, hvR⟩ := not_disjoint_iff_nonempty_inter.mp hn
    exact ⟨v, ⟨hvC, fun hv => region_subset hR hvR (D.V_subset_U hv)⟩, hvR⟩
  choose! v hv hvR using hhit
  have hJ : J.ncard ≤ (C.V \ D.V).ncard := by
    refine ncard_le_ncard_of_injOn v hv ?_ (C.finite_V.subset sdiff_subset)
    intro c hc b hb he
    have hreg := region_eq_of_mem (htri c hc.1 hc.2.1 hc.2.2.1) (htri b hb.1 hb.2.1 hb.2.2.1)
      (hvR c hc) (he.symm ▸ hvR b hb)
    have hEq := cap.isEmbedding.injective.image_injective hreg
    have he' := congrArg closure hEq
    rw [GM19.closure_discInt (π.Γ.isClosedDisc_closure_cell hc.1),
      GM19.closure_discInt (π.Γ.isClosedDisc_closure_cell hb.1)] at he'
    rw [← π.Γ.closure_cell_diff_N hc.1, he', π.Γ.closure_cell_diff_N hb.1]
  have hCJ : 2 * (C.V \ D.V).ncard ≤ C.length := by
    rw [sdiff_eq, Set.inter_comm]
    apply two_mul_ncard_le_length _ _ hC hCK
    intro _ _ _ hLink
    have hb := bipartite_of_preRadial hK.2.1 _ _ _ hLink
    change _ ∈ D.V ↔ _ ∉ D.V at hb
    simpa only [mem_compl_iff, not_not] using not_congr hb
  let X := (F ∩ π.Γ.N) ∪ ⋃ c ∈ (s : Set (Set π.S)), tilde c
  have hX : X ⊆ π.Γ.N := union_subset inter_subset_right
    (iUnion₂_subset fun c hc => π.Γ.tilde_subset_N ((hs c).mp hc).1)
  have hcard : X.ncard ≤ 4 * m := by
    change ((F ∩ π.Γ.N) ∪ ⋃ c ∈ (s : Set (Set π.S)), tilde c).ncard ≤ 4 * m
    have hnodes := ncard_union_le (F ∩ π.Γ.N) (⋃ c ∈ (s : Set (Set π.S)), tilde c)
    have htilde : (⋃ c ∈ (s : Set (Set π.S)), tilde c).ncard ≤ 3 * J.ncard := by
      refine (s.set_ncard_biUnion_le tilde).trans ?_
      calc
        ∑ c ∈ s, (tilde c).ncard ≤ ∑ _c ∈ s, 3 :=
          Finset.sum_le_sum fun c hc => π.Γ.ncard_tilde_cell_le ((hs c).mp hc).1
        _ = 3 * J.ncard := by
          have hsCard : s.card = J.ncard := (ncard_eq_toFinset_card J _).symm
          rw [Finset.sum_const_nat (fun _ _ => rfl), hsCard, Nat.mul_comm]
    omega
  obtain ⟨Δ, hΔ, hbd, hsmall, hcaps⟩ := exists_small_capped_disc_of_closed_normal_curve
    hT π htrue hw hred cap point hp e heF hF hn (by omega) hX (subset_union_left : F ∩ π.Γ.N ⊆ X)
    ((Nat.add_le_add hcard (Nat.mul_le_mul_right p hcard)).trans_lt hbudget) (by
      intro c hc hne
      have hskip : ¬ C.U ∩ (cap.emb '' closure c) ⊆ D.V := by
        intro h
        exact hne (hfixP (Or.inr (mem_iUnion₂.mpr
          ⟨c, ⟨hc, h⟩, mem_image_of_mem _ (subset_closure (hp c hc))⟩)))
      have hi : ¬ (c ∩ bd π.S).Nonempty := fun hb => hskip (hborder c hc hb)
      have htwo : (tilde c).ncard ≠ 2 := fun ht =>
        hne (hfixP (Or.inl (mem_image_of_mem _ (mem_image_of_mem _ (show c ∈ I from ⟨hc, hi, ht⟩)))))
      have hThree : 3 ≤ (tilde c).ncard := by have := hcell c hc; omega
      exact (subset_biUnion_of_mem (u := tilde) ((hs c).mpr ⟨hc, hi, hThree, hskip⟩)).trans subset_union_right)
  refine ⟨Δ, hΔ, hbd, hsmall, fun Θ hΘ => disjoint_left.mpr fun x hx hxc => ?_⟩
  exact disjoint_left.mp (hcaps Θ hΘ) hx (by
    change e x ∈ cap.cuffDisc Θ
    rw [hfix (Or.inr (cap.notMem_range hΘ hxc))]
    exact hxc)

end Paper2.ExtDT2014
