module

public import Paper2.Surfaces.ProjectiveContactTransport
public import Paper2.Surfaces.RootedEdgeDiscs
public import Paper2.Surfaces.RootedLinkage
public import GraphMinor.GM19.Cited
import GraphMinor.GM12.Section3DiscRegion
import GraphMinor.GM11.CitedResults
import Mathlib.Data.Set.Card.Arithmetic

/-! Applying Liu–Thomas Theorem 5.8 to the root disc and ten edge
discs in the cleared projective drawing. -/

public section

namespace Paper2.Surfaces

open GraphMinor GM10 GM11 GM14 Surface Set SimpleGraph

private theorem rootedFiveContact_union {X : Type} (root : Fin 5 → X)
    (a b : Fin 10 → X) :
    (⋃ i, rootedFiveContact root a b i) = range root ∪ ⋃ e, ({a e,b e} : Set X) := by
  ext x
  simp only [mem_iUnion, rootedFiveContact, mem_union]
  constructor
  · rintro ⟨i, h | h⟩
    · exact Or.inl ⟨i, (mem_singleton_iff.mp h).symm⟩
    · obtain ⟨⟨e, p⟩, _, rfl⟩ := h
      exact Or.inr ⟨e, by cases p <;> simp⟩
  · rintro (⟨i,rfl⟩ | ⟨e,h⟩)
    · exact ⟨i,Or.inl rfl⟩
    · rcases mem_insert_iff.mp h with rfl | h
      · exact ⟨rootedFiveLower e, Or.inr ⟨(e,true),rfl,rfl⟩⟩
      · obtain rfl := mem_singleton_iff.mp h
        exact ⟨rootedFiveUpper e, Or.inr ⟨(e,false),rfl,rfl⟩⟩

/-- Liu–Thomas Theorem 5.8, applied with one disc for the free rim
contacts and ten separated free-edge discs. The resulting pieces give
a clique minor with all five prescribed roots. -/
theorem rooted_five_of_free_projective_rim (LT2019_5_8 : GM19.GM12Theorem32Statement.{0}) :
    ∃ threshold : ℕ, ∀ {V : Type} {F : SimpleGraph V}
      (D : SimpleDrawing .projective F) {Γ : Drawing SurfaceKind.projective.Space}
      (_hΓ : Γ.IsSubdrawing D.drawing) {θ : ℕ}
      {T : Set (Hypergraph SurfaceKind.projective.Space (Set SurfaceKind.projective.Space) ×
        Hypergraph SurfaceKind.projective.Space (Set SurfaceKind.projective.Space))}
      {d : Set SurfaceKind.projective.Space → Set SurfaceKind.projective.Space → ℕ},
      threshold ≤ θ → HasTangleMetric Γ θ T d →
      ∀ (B : Set SurfaceKind.projective.Space) (root : Fin 5 ↪ V),
        IsClosedDisc B → Γ.U ∩ B ⊆ discBd B →
        (∀ i, (D.vertex (root i)).val ∈ discBd B) →
        IsFreeSet Γ.toHypergraph T θ (range fun i => (D.vertex (root i)).val) →
        ∃ M : MinorModel (clique 5) F, ∀ i, root i ∈ M.bag i ∧
          ∀ x ∈ M.bag i, (D.vertex x).val ∈ Γ.V := by
  classical
  have : ConnectedSpace SurfaceKind.projective.Space := by
    change ConnectedSpace (Quotient (Relation.EqvGen.setoid projectiveSide))
    infer_instance
  let hS := ProjectiveCharts.projective_isClosedSurface
  obtain ⟨η, _, hLink⟩ := LT2019_5_8 _ hS inferInstance 11 25
  refine ⟨5 + 11 * (2 * max η 3 + 7), ?_⟩
  intro V F D Γ hΓ θ T d hθ hm B root hB hInside hRootBd hRootFree
  let p (i : Fin 5) := (D.vertex (root i)).val
  have hp : Function.Injective p := Subtype.val_injective.comp (D.vertex.injective.comp root.injective)
  have hpV : range p ⊆ Γ.V ∩ discBd B := by
    rintro _ ⟨i,rfl⟩
    exact ⟨hRootFree.1 (mem_range_self i), hRootBd i⟩
  obtain ⟨R, hR, _, hUR, hVR⟩ := exists_empty_disc_at_rim_vertices hB
    hInside hpV (range_nonempty p)
  have hRnormal : Γ.U ∩ R = Γ.V ∩ discBd R := hUR.trans hVR.symm
  obtain ⟨edge, a, b, E, ρ, r₀, hr₀, hRmeet, hE, hEdis, hEsep⟩ :=
    exists_ten_free_edge_discs_off_root_disc hS hm hθ hR hRnormal
  let sites : Fin 11 → Set SurfaceKind.projective.Space := Fin.cases R E
  let regions : Fin 11 → Set SurfaceKind.projective.Space := Fin.cases r₀ ρ
  let points (i : Fin 11) : Set SurfaceKind.projective.Space :=
    Fin.cases (range p) (fun e => {a e,b e}) i
  have hInfo (i : Fin 11) : IsClosedDisc (sites i) ∧
      Γ.U ∩ sites i = Γ.V ∩ subBd (sites i) ∧ Γ.V ∩ subBd (sites i) = points i ∧
      IsFreeSet Γ.toHypergraph T θ (points i) ∧
      regions i ∈ Γ.R ∧ (regions i ∩ sites i).Nonempty := by
    refine Fin.cases ?_ (fun e => ?_) i
    · change IsClosedDisc R ∧ Γ.U ∩ R = Γ.V ∩ subBd R ∧ Γ.V ∩ subBd R = range p ∧
        IsFreeSet Γ.toHypergraph T θ (range p) ∧ r₀ ∈ Γ.R ∧ (r₀ ∩ R).Nonempty
      rw [GM14.IsClosedDisc.subBd_eq_discBd hS hR]
      exact ⟨hR,hRnormal,hVR,hRootFree,hr₀,hRmeet⟩
    · obtain ⟨_, _, hDisc, hMarks, hNormal, hFree, hr, hMeet, _, _⟩ := hE e
      change IsClosedDisc (E e) ∧ Γ.U ∩ E e = Γ.V ∩ subBd (E e) ∧
        Γ.V ∩ subBd (E e) = {a e,b e} ∧ IsFreeSet Γ.toHypergraph T θ {a e,b e} ∧
        ρ e ∈ Γ.R ∧ (ρ e ∩ E e).Nonempty
      rw [GM14.IsClosedDisc.subBd_eq_discBd hS hDisc]
      exact ⟨hDisc,hNormal,hNormal.symm.trans hMarks,
        (hNormal.symm.trans hMarks) ▸ hFree,hr,hMeet⟩
  have hAvoid (e : Fin 10) : Disjoint R (E e) := (hE e).2.2.2.2.2.2.2.2.1
  have hSites : Pairwise fun i j => Disjoint (sites i) (sites j) := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact hAvoid _
    · exact (hAvoid _).symm
    · exact hEdis (fun he => hij (congrArg Fin.succ he))
  have hpR (i : Fin 5) : p i ∈ discBd R := (hVR.symm.subset (mem_range_self i)).2
  have hEdgeMarks (e : Fin 10) : {a e,b e} ⊆ discBd (E e) := by
    have hEq := (hE e).2.2.2.2.1.symm.trans (hE e).2.2.2.1
    exact hEq.symm.subset.trans inter_subset_right
  have hFeasible := projective_rooted_five_contacts_feasible hR hp hpR
    (fun i => ⟨(hE i).2.2.1,(hE i).2.1,hEdgeMarks i⟩) hAvoid hEdis
  have hClasses : Pairwise fun i j => Disjoint (rootedFiveContact p a b i)
      (rootedFiveContact p a b j) := by
    obtain ⟨Q, _, hQ, he⟩ := hFeasible
    intro i j hij
    rw [← he i, ← he j]
    exact (hQ i j hij).mono inter_subset_left inter_subset_left
  have hAll : (⋃ i, rootedFiveContact p a b i) = ⋃ t : Fin 11, Γ.V ∩ subBd (sites t) := by
    rw [rootedFiveContact_union]
    ext x
    constructor
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨0, ((hInfo 0).2.2.1).symm.subset hx⟩
      · obtain ⟨e, he⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨e.succ, ((hInfo e.succ).2.2.1).symm.subset he⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hi' := (hInfo i).2.2.1.subset hi
      induction i using Fin.cases with
      | zero => exact Or.inl hi'
      | succ e => exact Or.inr (mem_iUnion.mpr ⟨e,hi'⟩)
  have hCard : (⋃ t : Fin 11, Γ.V ∩ subBd (sites t)).ncard ≤ 25 := by
    refine (ncard_iUnion_le_of_fintype _).trans ?_
    simp_rw [(hInfo _).2.2.1]
    rw [Fin.sum_univ_succ]
    change (range p).ncard + (∑ i : Fin 10, ({a i,b i} : Set _).ncard) ≤ 25
    rw [ncard_range_of_injective hp, Nat.card_fin]
    have hn (i : Fin 10) : ({a i,b i} : Set _).ncard = 2 := ncard_pair (hE i).2.1
    simp_rw [hn]
    simp
  obtain ⟨_, _, _, hSymm, _, _, _⟩ := gm15_theorem_9_1 Γ θ T d hS inferInstance hm
  have hFar : ∀ i j, i ≠ j → η ≤ d (regions i) (regions j) := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact (hE _).2.2.2.2.2.2.2.2.2
    · change η ≤ d (ρ _) r₀
      rw [hSymm _ (Or.inr ((hE _).2.2.2.2.2.2.1)) _ (Or.inr hr₀)]
      exact (hE _).2.2.2.2.2.2.2.2.2
    · exact hEsep _ _ (fun he => hij (congrArg Fin.succ he))
  have hRegion (i) (r : Set SurfaceKind.projective.Space) (hr : r ∈ Γ.R)
      (he : (r ∩ sites i).Nonempty) : r = regions i := by
    have hDisc := (hInfo i).1
    have hN := (hInfo i).2.1
    rw [GM14.IsClosedDisc.subBd_eq_discBd hS hDisc] at hN
    obtain ⟨_, _, _, _, hUnique⟩ := GM12.exists_unique_region_meeting_disc hS hDisc hN
    exact (hUnique r hr he).trans (hUnique (regions i) (hInfo i).2.2.2.2.1
      (hInfo i).2.2.2.2.2).symm
  have hEta : η ≤ θ := by have := le_max_left η 3; omega
  have hPieces := hLink sites Γ θ T d 5 (rootedFiveContact p a b)
    (fun t => ⟨(hInfo t).1,(hInfo t).2.1⟩) (fun _ _ h => hSites h) hCard hAll
    (fun _ _ h => hClasses h) hFeasible hEta hm
    (fun i j hij ri hi hri rj hj hrj => by rw [hRegion i ri hi hri, hRegion j rj hj hrj]; exact hFar i j hij)
    (fun i => ((hInfo i).2.2.1).symm ▸ (hInfo i).2.2.2.1)
  apply rooted_five_from_connecting_subdrawings_in D hΓ hPieces root (fun i => Or.inl rfl)
  intro i j hij
  obtain ⟨e, he⟩ := rootedFive_pair_present hij
  let u := D.vertex.symm ⟨a e,hΓ.1 (hE e).1.left_mem⟩
  let v := D.vertex.symm ⟨b e,hΓ.1 (hE e).1.right_mem⟩
  have hu : (D.vertex u).val = a e := congrArg Subtype.val (D.vertex.apply_symm_apply _)
  have hv : (D.vertex v).val = b e := congrArg Subtype.val (D.vertex.apply_symm_apply _)
  have hLinkEdge : Γ.toGraph.IsLink (edge e) (D.vertex u).val (D.vertex v).val := by
    rw [hu,hv]
    exact (hE e).1
  have huv : F.Adj u v := (subdrawing_edge_adj_or_eq D hΓ hLinkEdge).resolve_left
    (fun h => (hE e).2.1 (hu.symm.trans ((congrArg (fun x => (D.vertex x).val) h).trans hv)))
  have hLo : a e ∈ rootedFiveContact p a b (rootedFiveLower e) := Or.inr ⟨(e,true),rfl,rfl⟩
  have hHi : b e ∈ rootedFiveContact p a b (rootedFiveUpper e) := Or.inr ⟨(e,false),rfl,rfl⟩
  rcases Sym2.eq_iff.mp he with ⟨hi,hj⟩ | ⟨hj,hi⟩
  · exact ⟨u,v,huv,hi ▸ hu.symm ▸ hLo,hj ▸ hv.symm ▸ hHi⟩
  · exact ⟨v,u,huv.symm,hi ▸ hv.symm ▸ hHi,hj ▸ hu.symm ▸ hLo⟩

end Paper2.Surfaces
