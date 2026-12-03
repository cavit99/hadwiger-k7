module

public import GraphMinor.GM09.EarCompare
import GraphMinor.GM09.NestUncrossing

/-! The ring crossing and minimal-linkage arguments for a return to the
inner boundary in KNTW Theorem 10.2. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Graph Set GraphMinor GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface
open Topology

/-- When an excursion leaves a ring surrounding the inner disc, the
interior of the disc cut off by the excursion meets that ring. -/
theorem ring_meets_ear_interior {D Δ₀ c L A B : Set EuclideanPlane}
    {a b : EuclideanPlane} (E : EarData Δ₀ c L A B a b)
    (hD : IsClosedDisc D) (hinner : Δ₀ ⊆ interior D) (hdeep : ¬ c ⊆ D) :
    (interior L ∩ discBd D).Nonempty := by
  by_contra hn
  have hdis : Disjoint (interior L) (discBd D) :=
    disjoint_left.mpr fun x hx hy => hn ⟨x, hx, hy⟩
  have hconn : IsPreconnected (interior L) := by
    rw [interior_eq_discInt_plane E.disc]
    exact E.disc.isPreconnected_discInt
  rcases subset_interior_or_compl hD hconn hdis with hin | hout
  · apply hdeep
    have hLD : L ⊆ D := by
      rw [← closure_interior_of_isClosedDisc E.disc]
      exact closure_minimal (hin.trans interior_subset) hD.isCompact.isClosed
    exact E.c_subset_L.trans hLD
  · have ha : a ∈ closure (interior L) := by
      rw [closure_interior_of_isClosedDisc E.disc]
      exact E.c_subset_L E.left_mem_c
    obtain ⟨x, hxD, hxL⟩ := mem_closure_iff.mp ha _ isOpen_interior
      (hinner (Surface.discBd_subset Δ₀ E.left_mem))
    exact hout hxL (interior_subset hxD)

private theorem reroute_prescribed_ends {V E : Type} {G P T Q : Graph V E}
    {a b x y : V} (hP : IsGraphPathWithEnds G P a b)
    (hT : IsGraphPathWithEnds G T x y) (hTP : T ≤ P) (hQ : IsGraphPathWithEnds G Q x y) :
    ∃ P', IsGraphPathWithEnds G P' a b ∧ V(P') ⊆ V(P) ∪ V(Q) ∧
      E(P') ⊆ (E(P) \ E(T)) ∪ E(Q) := by
  rcases exists_decomp_of_isGraphPathWithEnds_le hP hT hTP with
    ⟨A, B, hA, hB, ha, hb, _, hAd, hBd⟩ | ⟨A, B, hA, hB, ha, hb, _, hAd, hBd⟩
  · exact reroute_path_along_arc hP hTP ⟨A, B, hA, hB, ha, hb, hAd, hBd⟩ hQ
  · exact reroute_path_along_arc hP hTP ⟨A, B, hA, hB, ha, hb, hAd, hBd⟩ hQ.symm

/-- A linkage minimising its union with fixed rings cannot shortcut an
off-ring edge along a ring arc unless another linkage path blocks the
arc. The minimisation keeps both the endpoint pairs and the absence of
extra boundary visits. -/
theorem exists_linkage_blocking_ring_returns {V E : Type} {G : Graph V E}
    {s r : ℕ} (C : Fin s → Graph V E) (hCG : ∀ j, C j ≤ G)
    (hfin : E(G).Finite) (B : Set V) (a b : Fin r → V)
    (hex : ∃ P : Fin r → Graph V E,
      (∀ i, IsGraphPathWithEnds G (P i) (a i) (b i) ∧ V(P i) ∩ B = {a i, b i}) ∧
      Pairwise (fun i j => Disjoint V(P i) V(P j))) :
    ∃ P : Fin r → Graph V E,
      (∀ i, IsGraphPathWithEnds G (P i) (a i) (b i) ∧ V(P i) ∩ B = {a i, b i}) ∧
      Pairwise (fun i j => Disjoint V(P i) V(P j)) ∧
      ∀ (i : Fin r) (j : Fin s) {T Q : Graph V E} {x y : V},
        T ≤ P i → IsGraphPathWithEnds G T x y → Q ≤ C j →
        IsGraphPathWithEnds G Q x y → Disjoint V(Q) B →
        (∃ e ∈ E(T), ∀ k, e ∉ E(C k)) →
        ∃ k ≠ i, (V(Q) ∩ V(P k)).Nonempty := by
  classical
  let valid (P : Fin r → Graph V E) : Prop :=
    (∀ i, IsGraphPathWithEnds G (P i) (a i) (b i) ∧ V(P i) ∩ B = {a i, b i}) ∧
    Pairwise (fun i j => Disjoint V(P i) V(P j))
  obtain ⟨D, P, hP, hmin⟩ :=
    exists_min_totalUnionEdges (fun D P => D = C ∧ valid P) (by
      obtain ⟨P, hP⟩ := hex
      exact ⟨C, P, rfl, hP⟩)
  obtain ⟨hDC, hpath, hdis⟩ := hP
  subst D
  refine ⟨P, hpath, hdis, ?_⟩
  intro i j T Q x y hTP hT hQC hQ hQB hedge
  by_contra hblocked
  have hfree (k : Fin r) (hk : k ≠ i) : Disjoint V(Q) V(P k) := by
    exact disjoint_left.mpr fun v hvQ hvP => hblocked ⟨k, hk, v, hvQ, hvP⟩
  obtain ⟨P', hP', hV', hE'⟩ := reroute_prescribed_ends (hpath i).1 hT hTP hQ
  obtain ⟨e, he, ho⟩ := hedge
  obtain ⟨hd', hlt⟩ := totalUnionEdges_lt_of_reroute_path hfin hCG
    (fun k => (hpath k).1.le) hdis hTP hQC hV' hE' hfree he ho
  apply (not_lt_of_ge (hmin C (Function.update P i P') ⟨rfl, ⟨?_, hd'⟩⟩)) hlt
  intro k
  by_cases hk : k = i
  · subst k
    rw [Function.update_self]
    refine ⟨hP', subset_antisymm ?_ ?_⟩
    · rintro v ⟨hv, hvB⟩
      rcases hV' hv with hp | hq
      · exact (hpath i).2 ▸ ⟨hp, hvB⟩
      · exact (disjoint_left.mp hQB hq hvB).elim
    · have haB : a i ∈ B := ((hpath i).2 ▸ mem_insert _ _ :
        a i ∈ V(P i) ∩ B).2
      have hbB : b i ∈ B := ((hpath i).2 ▸ mem_insert_of_mem _ (mem_singleton _) :
        b i ∈ V(P i) ∩ B).2
      rintro v (rfl | rfl)
      · exact ⟨hP'.left_mem, haB⟩
      · exact ⟨hP'.right_mem, hbB⟩
  · rw [Function.update_of_ne hk]
    exact hpath k

end Paper2.ExtLinkages
