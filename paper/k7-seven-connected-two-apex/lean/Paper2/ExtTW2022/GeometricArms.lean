module

public import Paper2.ExtTW2022.CollarObstruction
public import Paper2.ExtTW2022.NooseSeparator
import GraphMinor.Surface.DiscMerge

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

/-- A preconnected subset of the drawing joining the outer boundary to
the enclosed disc meets the intervening noose. A graph walk is not
required: a crossing of two drawn edges may connect the subset. -/
theorem geometric_arm_meets_noose {S : Type} [TopologicalSpace S]
    (hS : IsClosedSurface S) {E Δ P : Set S} (hΔ : IsClosedDisc Δ) (hΔE : Δ ⊆ E)
    (hP : IsPreconnected P) (hOut : (P ∩ discBd E).Nonempty) (hIn : (P ∩ Δ).Nonempty) :
    (P ∩ discBd Δ).Nonempty := by
  let : T2Space S := hS.2.1
  by_contra h
  have hDisj : Disjoint P (discBd Δ) := Set.disjoint_iff_inter_eq_empty.mpr
    (not_nonempty_iff_eq_empty.mp h)
  have hMan (x : S) := (hS.2.2 x).isManifoldPoint
  rcases hΔ.side hMan hP hDisj with hInner | hOuter
  · obtain ⟨x, hxP, hxE⟩ := hOut
    exact (discInt_mono hMan hΔ hΔE (hInner hxP)).2 hxE
  · obtain ⟨x, hxP, hxΔ⟩ := hIn
    exact Set.disjoint_left.mp hOuter hxP hxΔ

/-- Pairwise disjoint geometric arms give a lower bound for the number
of drawn vertices of any separating noose. -/
theorem geometric_arms_le_noose_boundary {S V : Type} [TopologicalSpace S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) {m : ℕ} (P : Fin m → Set S)
    (hP : ∀ i, IsPreconnected (P i)) (hSupport : ∀ i, P i ⊆ R.support)
    (hOut : ∀ i, (P i ∩ discBd R.rendition.disk).Nonempty)
    (hIn : ∀ i, (P i ∩ R.vortex).Nonempty)
    (hDisj : Pairwise fun i j => Disjoint (P i) (P j))
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hΔE : Δ ⊆ R.rendition.disk)
    (hVortex : R.vortex ⊆ Δ) (hbd : discBd Δ ∩ R.support ⊆ range R.point) :
    m ≤ (R.rendition.dec.boundary Δ).ncard := by
  classical
  have hHit (i : Fin m) : ∃ v, R.point v ∈ P i ∧ v ∈ R.rendition.dec.boundary Δ := by
    obtain ⟨p, hp, hpBd⟩ := geometric_arm_meets_noose hS hΔ hΔE (hP i) (hOut i)
      ((hIn i).mono (inter_subset_inter_right _ hVortex))
    obtain ⟨v, rfl⟩ := hbd ⟨hpBd, hSupport i hp⟩
    exact ⟨v, hp, hpBd⟩
  choose f hf using hHit
  have hInj : Function.Injective f := by
    intro i j he
    by_contra hn
    exact Set.disjoint_left.mp (hDisj hn) (hf i).1 (he.symm ▸ (hf j).1)
  have hLe := ncard_le_ncard (range_subset_iff.mpr fun i => (hf i).2 :
    range f ⊆ R.rendition.dec.boundary Δ)
  rwa [ncard_range_of_injective hInj, Nat.card_fin] at hLe

/-- Incompatible geometric and graph linkage bounds exclude the second
tightness alternative. The first is excluded by the supplied graph
separator lower bound. -/
theorem not_isTight_of_geometric_arms {S V : Type} [TopologicalSpace S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) {m θ : ℕ} (P : Fin m → Set S)
    (hP : ∀ i, IsPreconnected (P i)) (hSupport : ∀ i, P i ⊆ R.support)
    (hOut : ∀ i, (P i ∩ discBd R.rendition.disk).Nonempty)
    (hIn : ∀ i, (P i ∩ R.vortex).Nonempty)
    (hDisj : Pairwise fun i j => Disjoint (P i) (P j))
    (hGraph : ∀ k, TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex) k → k < m)
    (hSep : ∀ Z : Set V, (∀ ⦃x y⦄, x ∈ Ω.bar → y ∈ R.rendition.dec.boundary R.vortex →
      ∀ p : G.Walk x y, p.IsPath → (twWalkVertices p ∩ Z).Nonempty) → θ < Z.ncard) :
    ¬ R.IsTight θ := by
  rintro (⟨Z, hZ, hHit⟩ | ⟨Δ, hΔ, hVortex, hΔE, hbd, _, ⟨L⟩, _⟩)
  · exact (Nat.not_lt_of_ge hZ) (hSep Z hHit)
  · have hBound := geometric_arms_le_noose_boundary hS R P hP hSupport hOut hIn hDisj
      hΔ hΔE hVortex (hbd.trans (image_subset_range _ _))
    exact (Nat.not_lt_of_ge hBound) (hGraph _ L)

/-- The closed-node count of every nest is maximal when its traces have
only rim contacts and every other drawn vertex can reach the vortex
through the drawing with those contacts removed. -/
theorem nest_nodeCount_eq_of_geometric_reach {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    {R : TWCylindricalRendition (S := S) G Ω}
    (hGrounded : ∀ C : R.GroundedCycle, range C.junction = Ω.bar)
    (hReach : ∀ x ∉ Ω.bar, ∃ P : Set S, IsPreconnected P ∧
      P ⊆ R.support \ R.point '' Ω.bar ∧ R.point x ∈ P ∧ (P ∩ R.vortex).Nonempty)
    {n : ℕ} (D : R.Nest n) (i : Fin n) :
    D.nodeCount i = R.rendition.dec.nodes.ncard := by
  let : T2Space S := hS.2.1
  have hTrace (x : V) : R.point x ∈ (D.cycle i).trace ↔ x ∈ Ω.bar := by
    rw [grounded_trace_vertex_mem_iff, hGrounded]
  have hAll (x : V) : R.point x ∈ D.disk i := by
    by_cases hx : x ∈ Ω.bar
    · exact discBd_subset _ ((D.trace i).symm ▸ (hTrace x).mpr hx)
    · obtain ⟨P, hP, hSub, hxP, y, hyP, hyV⟩ := hReach x hx
      have hDisj : Disjoint P (discBd (D.disk i)) := by
        refine Set.disjoint_left.mpr fun p hp hpb => ?_
        have hpT : p ∈ (D.cycle i).trace := D.trace i ▸ hpb
        obtain ⟨v, _, rfl⟩ := (D.cycle i).trace_drawn_nodes ⟨hpT, (hSub hp).1⟩
        exact (hSub hp).2 (mem_image_of_mem _ ((hTrace v).mp hpT))
      rcases (D.disk_closed i).side (fun z => (hS.2.2 z).isManifoldPoint) hP hDisj with h | h
      · exact (h hxP).1
      · exact (Set.disjoint_left.mp h hyP (D.surrounds i hyV)).elim
  have hVertices : R.rendition.dec.discVertices (D.disk i) = univ := eq_univ_of_forall hAll
  rw [TWCylindricalRendition.Nest.nodeCount, hVertices, inter_univ]

end Paper2.ExtTW2022
