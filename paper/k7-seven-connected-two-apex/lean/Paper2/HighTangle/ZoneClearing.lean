module

public import Paper2.HighTangle.Dispersion
public import GraphMinor.GM14.Section3
import GraphMinor.GM11.Walks

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor Surface Set Topology

/-- Dvořák–Thomas, Lemma 26, at orders where the tangle guarantees at least two edges. -/
def DT2014_far_edge : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S], IsClosedSurface S →
    ∀ {H : Drawing S} {θ : ℕ}
      {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))} {d : Set S → Set S → ℕ},
      3 ≤ θ → GM14.HasTangleMetric H θ T d →
      ∀ a ∈ H.A, ∃ e ∈ H.E, d a e = θ

/-- Dvořák–Thomas, Lemma 33, citing Graph Minors XIV (9.2). -/
def DT2014_zone : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S], IsClosedSurface S →
    ∀ {H : Drawing S} {θ : ℕ}
      {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))} {d : Set S → Set S → ℕ},
      GM14.HasTangleMetric H θ T d →
      ∀ a ∈ H.A, ∀ t : ℕ, 2 ≤ t → t + 3 ≤ θ →
        ∃ Λ : Set S, GM14.IsLambdaZoneAround H d (t + 2) a Λ ∧
          ∀ b ∈ H.A, d a b < t → b ⊆ Λ

/-- Dvořák–Thomas, Lemma 34, citing Graph Minors XII (7.10), in the
clearing formulation of Graph Minors XIV (3.2). -/
def DT2014_clear : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S], IsClosedSurface S →
    ∀ {H : Drawing S} {θ t : ℕ}
      {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))} {d : Set S → Set S → ℕ},
      GM14.HasTangleMetric H θ T d → 4 * t + 3 ≤ θ → ∀ {a Λ},
      GM14.IsLambdaZoneAround H d t a Λ →
      ∃ T' d', GM14.IsClearedTangle H T d θ t Λ T' d'

/-- Clear a finite list of groups of bounded tangle diameter, as in
Lemma 4.4. Each nonempty surviving group takes one zone. The resulting
drawing retains a respectful tangle. Distances between surviving vertices
are bounded by their original distances. -/
theorem clear_bounded_diameter_groups (zone : DT2014_zone) (clear : DT2014_clear)
    {S : Type} [TopologicalSpace S] [T2Space S] (hS : IsClosedSurface S)
    (R : ℕ) (groups : List (Set S)) {H : Drawing S} {θ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))} {d : Set S → Set S → ℕ}
    (hT : GM14.HasTangleMetric H θ T d)
    (horder : groups.length * (4 * (R + 4) + 2) + 1 ≤ θ)
    (hgroups : ∀ B ∈ groups, ∀ x ∈ B ∩ H.V, ∀ y ∈ B ∩ H.V, d {x} {y} ≤ R) :
    ∃ (H' : Drawing S) (θ' : ℕ)
      (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) (d' : Set S → Set S → ℕ)
      (newFaces : Finset (Set S)),
      H'.IsSubdrawing H ∧ θ - groups.length * (4 * (R + 4) + 2) ≤ θ' ∧
      GM14.HasTangleMetric H' θ' T' d' ∧ (∀ B ∈ groups, Disjoint H'.V B) ∧
      newFaces.card ≤ groups.length ∧ H'.R ⊆ H.R ∪ (newFaces : Set (Set S)) ∧
      ∀ x ∈ H'.V, ∀ y ∈ H'.V, d' {x} {y} ≤ d {x} {y} := by
  classical
  induction groups generalizing H θ T d with
  | nil =>
    exact ⟨H, θ, T, d, ∅, ⟨Subset.rfl, Subset.rfl⟩, by simp, hT,
      fun _ h => (List.not_mem_nil h).elim, by simp, Set.subset_union_left, fun _ _ _ _ => le_rfl⟩
  | cons B rest ih =>
    rw [List.length_cons, Nat.add_mul, Nat.one_mul] at horder ⊢
    by_cases hB : Disjoint H.V B
    · obtain ⟨H', θ', T', d', newFaces, hsub, hlo, hmetric, hfree, hcard, hfaces, hdist⟩ := ih hT
        (by omega) (fun U hU => hgroups U (List.mem_cons_of_mem _ hU))
      refine ⟨H', θ', T', d', newFaces, hsub, by omega, hmetric, ?_, by omega, hfaces, hdist⟩
      intro U hU
      exact (List.mem_cons.1 hU).elim (fun he => he.symm ▸ hB.mono_left hsub.1) (hfree U)
    · obtain ⟨x, hxH, hxB⟩ := Set.not_disjoint_iff_nonempty_inter.1 hB
      have atom {J : Drawing S} {x : S} (hx : x ∈ J.V) : ({x} : Set S) ∈ J.A :=
        Or.inl (Or.inl ⟨x, hx, rfl⟩)
      obtain ⟨Λ, hΛ, hin⟩ := zone hS hT {x} (atom hxH) (R + 2) (by omega) (by omega)
      let H₁ := GM14.clearedSubdrawing H Λ
      have hsub : H₁.IsSubdrawing H := GM14.clearedSubdrawing_isSubdrawing H Λ
      have hcost : 4 * (R + 2 + 2) + 3 ≤ θ := by omega
      obtain ⟨T₁, d₁, hclear⟩ := clear hS hT hcost hΛ
      have hd₁ (v : S) (hv : v ∈ H₁.V) (w : S) (hw : w ∈ H₁.V) :
          d₁ {v} {w} ≤ d {v} {w} :=
        (hclear.dist_bounds _ (atom (hsub.1 hv)) _ (atom (hsub.1 hw))
          _ (atom hv) _ (atom hw) Subset.rfl Subset.rfl).2
      have hfree₁ : Disjoint H₁.V B := by
        refine Set.disjoint_left.2 fun v hv hvB => ?_
        have hv' := H₁.V_subset_U hv
        change v ∈ (GM14.clearedSubdrawing H Λ).U at hv'
        rw [GM14.clearedSubdrawing_U hΛ] at hv'
        have hnear := hgroups B List.mem_cons_self x ⟨hxB, hxH⟩ v ⟨hvB, hsub.1 hv⟩
        exact hv'.2 (hin {v} (atom (hsub.1 hv)) (by omega) (mem_singleton v))
      obtain ⟨H', θ', T', d', newFaces, hsub', hlo, hmetric, hfree, hcard, hfaces, hdist⟩ := ih hclear.hasMetric
        (by omega) (fun U hU v hv w hw =>
          (hd₁ v hv.2 w hw.2).trans
            (hgroups U (List.mem_cons_of_mem _ hU) v ⟨hv.1, hsub.1 hv.2⟩ w ⟨hw.1, hsub.1 hw.2⟩))
      refine ⟨H', θ', T', d', insert Λ newFaces, ⟨hsub'.1.trans hsub.1, hsub'.2.trans hsub.2⟩,
        by omega, hmetric, ?_, ?_, ?_,
        fun v hv w hw => (hdist v hv w hw).trans (hd₁ v (hsub'.1 hv) w (hsub'.1 hw))⟩
      · intro U hU
        exact (List.mem_cons.1 hU).elim (fun he => he.symm ▸ hfree₁.mono_left hsub'.1) (hfree U)
      · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcard 1)
      · intro f hf
        rcases hfaces hf with hf | hf
        · rcases GM14.clearedSubdrawing_region_eq_or_mem_R hΛ hf with rfl | hf
          · exact Or.inr (Finset.mem_insert_self _ _)
          · exact Or.inl hf
        · exact Or.inr (Finset.mem_insert_of_mem hf)

/-- The metric laws on the vertex atoms of a drawing. -/
def VertexTangleDistance {S : Type} [TopologicalSpace S] (H : Drawing S) (d : Set S → Set S → ℕ) : Prop :=
  let δ : H.V → H.V → ℕ := fun x y => d {x.val} {y.val}
  (∀ x, δ x x = 0) ∧ (∀ x y, δ x y = δ y x) ∧
    ∀ x y z, δ x z ≤ δ x y + δ y z

/-- Clear the neighbourhood of one concentrated apex. Failure to obtain
`m` dispersed roots bounds the number of new faces by `m - 1` and the
total order loss by `(m - 1) * (4 * (4 * r + 4) + 2)`. -/
theorem clear_nondispersed_vertices (zone : DT2014_zone) (clear : DT2014_clear)
    {S : Type} [TopologicalSpace S] [T2Space S] (hS : IsClosedSurface S)
    {H : Drawing S} {θ : ℕ} {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} (hT : GM14.HasTangleMetric H θ T d)
    (r m : ℕ) (X : Set H.V)
    (hn : (m - 1) * (4 * (4 * r + 4) + 2) + 1 ≤ θ) :
    let δ : H.V → H.V → ℕ := fun x y => d {x.val} {y.val}
    (∀ x, δ x x = 0) → (∀ x y, δ x y = δ y x) →
    (∀ x y z, δ x z ≤ δ x y + δ y z) →
    (∀ Y ⊆ X, Separated δ (2 * r + 1) Y → Y.ncard < m) →
    ∃ (H' : Drawing S) (θ' : ℕ)
      (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) (d' : Set S → Set S → ℕ)
      (newFaces : Finset (Set S)),
      H'.IsSubdrawing H ∧ θ - (m - 1) * (4 * (4 * r + 4) + 2) ≤ θ' ∧
      GM14.HasTangleMetric H' θ' T' d' ∧ Disjoint H'.V (Subtype.val '' X) ∧
      newFaces.card ≤ m - 1 ∧ H'.R ⊆ H.R ∪ (newFaces : Set (Set S)) ∧
      ∀ x ∈ H'.V, ∀ y ∈ H'.V, d' {x} {y} ≤ d {x} {y} := by
  classical
  intro δ hself hsymm htri hp
  let : Finite H.V := H.finite_V.to_subtype
  obtain ⟨C, _, hC, hcover⟩ :=
    cover_of_no_dispersed_set δ (2 * r + 1) m hsymm hself (by omega) X hp
  let ball (x : H.V) : Set S := Subtype.val '' {y ∈ X | δ x y < 2 * r + 1}
  let groups := ((Set.toFinite C).toFinset.toList).map ball
  have hlength : groups.length ≤ m - 1 := by
    rw [List.length_map, Finset.length_toList, ← Set.ncard_eq_toFinset_card C]
    omega
  have hbudget := Nat.mul_le_mul_right (4 * (4 * r + 4) + 2) hlength
  have hdia : ∀ B ∈ groups, ∀ x ∈ B ∩ H.V, ∀ y ∈ B ∩ H.V, d {x} {y} ≤ 4 * r := by
    intro B hB v hv w hw
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hB
    obtain ⟨v', hv', rfl⟩ := hv.1
    obtain ⟨w', hw', rfl⟩ := hw.1
    have he := htri v' x w'
    rw [hsymm v' x] at he
    have hb := hv'.2
    have hc := hw'.2
    change δ v' w' ≤ 4 * r
    omega
  obtain ⟨H', θ', T', d', newFaces, hsub, hlo, hmetric, hfree, hcard, hfaces, hdist⟩ :=
    clear_bounded_diameter_groups zone clear hS (4 * r) groups hT (by omega) hdia
  refine ⟨H', θ', T', d', newFaces, hsub, by omega, hmetric, Set.disjoint_left.2 ?_,
    hcard.trans hlength, hfaces, hdist⟩
  rintro _ hv ⟨v, hvX, rfl⟩
  obtain ⟨x, hx, hdist⟩ := hcover v hvX
  have hg : ball x ∈ groups := List.mem_map.2
    ⟨x, Finset.mem_toList.2 ((Set.toFinite C).mem_toFinset.2 hx), rfl⟩
  exact Set.disjoint_left.1 (hfree (ball x) hg) hv ⟨v, ⟨hvX, hdist⟩, rfl⟩

/-- The tracked faces cover the old designated faces and every point lost from
the original drawing, including interiors of deleted edges. -/
theorem carry_designated_faces_cover {S : Type} [TopologicalSpace S]
    {H H' : Drawing S} (hsub : H'.IsSubdrawing H)
    (original newFaces : Finset (Set S)) (horiginal : (original : Set (Set S)) ⊆ H.R)
    (hnew : H'.R ⊆ H.R ∪ (newFaces : Set (Set S))) :
    ∃ F : Finset (Set S), F.card ≤ original.card + newFaces.card ∧
      (F : Set (Set S)) ⊆ H'.R ∧
      (∀ f ∈ original, ∃ g ∈ F, f ⊆ g) ∧ H.U \ H'.U ⊆ ⋃ f ∈ F, f := by
  classical
  let F := (original ∪ newFaces).filter (fun f => f ∈ H'.R)
  refine ⟨F, (Finset.card_filter_le _ _).trans (Finset.card_union_le _ _),
    fun _ hf => (Finset.mem_filter.1 hf).2, ?_, ?_⟩
  · intro f hf
    obtain ⟨x, hx, rfl⟩ := horiginal hf
    have hU : H'.U ⊆ H.U := Drawing.IsSubdrawing.U_subset hsub
    have hx' : x ∉ H'.U := fun h => hx.2 (hU h)
    let g := connectedComponentIn (univ \ H'.U) x
    have hg : g ∈ H'.R := ⟨x, ⟨mem_univ _, hx'⟩, rfl⟩
    refine ⟨g, Finset.mem_filter.2 ⟨?_, hg⟩, connectedComponentIn_mono x (sdiff_subset_sdiff_right hU)⟩
    rcases hnew hg with h | h
    · obtain ⟨y, _, he⟩ := h
      have hxg : x ∈ g := mem_connectedComponentIn ⟨mem_univ _, hx'⟩
      have hxold : x ∈ connectedComponentIn (univ \ H.U) y := he.symm ▸ hxg
      have hEq : g = connectedComponentIn (univ \ H.U) x := he.symm.trans (connectedComponentIn_eq hxold)
      exact Finset.mem_union_left _ (hEq.symm ▸ hf)
    · exact Finset.mem_union_right _ h
  · rintro x ⟨hx, hx'⟩
    let g := connectedComponentIn (univ \ H'.U) x
    have hxg : x ∈ g := mem_connectedComponentIn ⟨mem_univ _, hx'⟩
    have hg : g ∈ H'.R := ⟨x, ⟨mem_univ _, hx'⟩, rfl⟩
    have hn : g ∉ H.R := by
      rintro ⟨v, _, he⟩
      exact (connectedComponentIn_subset _ v (he.symm ▸ hxg)).2 hx
    exact mem_iUnion₂.2 ⟨g, Finset.mem_filter.2
      ⟨Finset.mem_union_right _ ((hnew hg).resolve_left hn), hg⟩, hxg⟩

/-- Mark the surviving designated faces and the new regions created by
clearing. The marked regions contain the original designated faces and
the vertices removed from the drawing. -/
theorem carry_designated_faces {S : Type} [TopologicalSpace S] [T2Space S]
    {H H' : Drawing S} (hsub : H'.IsSubdrawing H) (original newFaces : Finset (Set S))
    (horiginal : (original : Set (Set S)) ⊆ H.R)
    (hnew : H'.R ⊆ H.R ∪ (newFaces : Set (Set S))) :
    ∃ F : Finset (Set S), F.card ≤ original.card + newFaces.card ∧
      (F : Set (Set S)) ⊆ H'.R ∧
      (∀ f ∈ original, ∃ g ∈ F, f ⊆ g) ∧ H.V \ H'.V ⊆ ⋃ f ∈ F, f := by
  obtain ⟨F, hcard, hfaces, hcarry, hcover⟩ := carry_designated_faces_cover hsub original newFaces horiginal hnew
  refine ⟨F, hcard, hfaces, hcarry, ?_⟩
  rintro x ⟨hxH, hxH'⟩
  refine hcover ⟨H.V_subset_U hxH, fun hU => ?_⟩
  obtain ⟨e, he, hxe⟩ := H'.exists_edge_of_mem hU hxH'
  exact ((hsub.2 he).2.1 hxe).2 hxH

/-- The clean-copy count in Theorem 4.2 and Lemma 4.4. A face of the
drawing that meets a closed disc bounded by the drawing lies on that
side of the boundary. Thus each designated face can obstruct one copy. -/
theorem some_disc_avoids_designated_faces {S : Type} [TopologicalSpace S]
    {H : Drawing S} (F : Finset (Set S)) (hF : (F : Set (Set S)) ⊆ H.R)
    {n : ℕ} (hcard : F.card < n) (Δ : Fin n → Set S)
    (hclosed : ∀ i, IsClosed (Δ i)) (hboundary : ∀ i, frontier (Δ i) ⊆ H.U)
    (hdisjoint : Pairwise fun i j => Disjoint (Δ i) (Δ j)) :
    ∃ i, ∀ f ∈ F, Disjoint (Δ i) f := by
  classical
  have contained (i : Fin n) {f : Set S} (hf : f ∈ F) (hmeets : (Δ i ∩ f).Nonempty) :
      f ⊆ Δ i := by
    obtain ⟨v, _, he⟩ := hF hf
    have hpre : IsPreconnected f := he.symm ▸ isPreconnected_connectedComponentIn
    have hout : f ⊆ univ \ H.U := he.symm ▸ connectedComponentIn_subset _ v
    have hcover : f ⊆ interior (Δ i) ∪ (Δ i)ᶜ := by
      intro x hx
      by_cases hxΔ : x ∈ Δ i
      · refine Or.inl ?_
        by_contra hxi
        exact (hout hx).2 (hboundary i ⟨subset_closure hxΔ, hxi⟩)
      · exact Or.inr hxΔ
    have hsep : Disjoint (interior (Δ i)) (Δ i)ᶜ :=
      disjoint_compl_right.mono_left interior_subset
    rcases hpre.subset_or_subset isOpen_interior (hclosed i).isOpen_compl hsep hcover with h | h
    · exact h.trans interior_subset
    · obtain ⟨x, hx, hxf⟩ := hmeets
      exact (h hxf hx).elim
  by_contra! hn
  choose face hface hmeet using hn
  let map (i : Fin n) : F := ⟨face i, hface i⟩
  have hinj : Function.Injective map := by
    intro i j he
    by_contra hij
    have hsame : face i = face j := congrArg Subtype.val he
    obtain ⟨x, hx, hxf⟩ := Set.not_disjoint_iff_nonempty_inter.1 (hmeet i)
    have hxj := contained j (hface j) (Set.not_disjoint_iff_nonempty_inter.1 (hmeet j)) (hsame ▸ hxf)
    exact Set.disjoint_left.1 (hdisjoint hij) hx hxj
  exact hcard.not_ge (by simpa using Nat.card_le_card_of_injective map hinj)

end Paper2.HighTangle
