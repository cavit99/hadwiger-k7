module

public import Paper2.Surfaces.ProjectiveK6
public import Paper2.Surfaces.ProjectiveCharts
public import GraphMinor.GM12.Defs
public import GraphMinor.GM12.Section4EndPartition
import GraphMinor.GM12.Section4SourceDiscs
import GraphMinor.GM12.Section4FiniteMarkedDiscJoin
import GraphMinor.GM12.Section3MeetingDiscBoundaries

/-! The source disc configuration for five prescribed projective roots. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor SimpleGraph Set Surface Topology

/-- The smaller endpoint of each of the ten edges among the roots. -/
def rootedFiveLower (e : Fin 10) : Fin 5 :=
  ![0,0,0,0,1,1,1,2,2,3] e

/-- The larger endpoint of each of the ten edges among the roots. -/
def rootedFiveUpper (e : Fin 10) : Fin 5 :=
  ![1,2,3,4,2,3,4,3,4,4] e

theorem rootedFive_pair_present {i j : Fin 5} (h : i ≠ j) :
    ∃ e, s(rootedFiveLower e,rootedFiveUpper e) = s(i,j) :=
  (show ∀ i j : Fin 5, i ≠ j → ∃ e, s(rootedFiveLower e,rootedFiveUpper e) = s(i,j)
    by decide) i j h

/-- A root disc and ten edge discs, with each branch prescribed its
root-disc point and one endpoint on each incident edge disc. -/
def rootedFiveContact {X : Type} (root : Fin 5 → X) (p q : Fin 10 → X) (v : Fin 5) : Set X :=
  {root v} ∪ GM12.edgeEndClass
    (fun x : Fin 10 × Bool => if x.2 then p x.1 else q x.1)
    (fun x => if x.2 then rootedFiveLower x.1 else rootedFiveUpper x.1) v

end Paper2.Surfaces

end

public section

namespace Paper2.Surfaces

open GraphMinor SimpleGraph Set Surface Topology

noncomputable section

private abbrev CliqueEdge := (clique 6).edgeSet

private theorem exists_oriented_clique_ends (e : CliqueEdge) :
    ∃ u v : Fin 6, e.val = s(u,v) ∧ u < v := by
  obtain ⟨⟨u,v⟩,hne⟩ := e
  rcases lt_or_gt_of_ne (show u ≠ v from hne) with h | h
  · exact ⟨u,v,rfl,h⟩
  · exact ⟨v,u,Sym2.eq_swap,h⟩

private theorem drawing_clique_link {s : SurfaceKind} (D : SimpleDrawing s (clique 6))
    {e : CliqueEdge} {u v : Fin 6} (he : e.val = s(u,v)) :
    D.drawing.toGraph.IsLink (D.edge e).val (D.vertex u).val (D.vertex v).val := by
  refine ⟨(D.edge e).property,(D.vertex u).property,(D.vertex v).property,?_⟩
  ext x
  constructor
  · rintro ⟨hx,hv⟩
    let w := D.vertex.symm ⟨x,hv⟩
    have hw : (D.vertex w).val = x := congrArg Subtype.val (D.vertex.apply_symm_apply _)
    have hwe := (D.incident w e).mp (hw.symm ▸ hx)
    rw [he,Sym2.mem_iff] at hwe
    exact hwe.imp (fun h => hw.symm.trans (congrArg (fun i => (D.vertex i).val) h))
      (fun h => hw.symm.trans (congrArg (fun i => (D.vertex i).val) h))
  · rintro (rfl | rfl)
    · exact ⟨(D.incident u e).mpr (he.symm ▸ Sym2.mem_mk_left _ _),(D.vertex u).property⟩
    · exact ⟨(D.incident v e).mpr (he.symm ▸ Sym2.mem_mk_right _ _),(D.vertex v).property⟩

private theorem exists_clique_vertex_edge_discs {s : SurfaceKind} [T2Space s.Space]
    [ConnectedSpace s.Space] (hS : IsClosedSurface s.Space) (D : SimpleDrawing s (clique 6))
    (lo hi : CliqueEdge → Fin 6) (hE : ∀ e, e.val = s(lo e,hi e)) (hLt : ∀ e, lo e < hi e) :
    ∃ (A : Fin 6 → Set s.Space) (B : CliqueEdge → Set s.Space) (a b : CliqueEdge → s.Space),
      (∀ v, IsClosedDisc (A v)) ∧ Pairwise (fun v w => Disjoint (A v) (A w)) ∧
      (∀ e, IsClosedDisc (B e) ∧ a e ≠ b e ∧ {a e,b e} ⊆ discBd (B e)) ∧
      Pairwise (fun e f => Disjoint (B e) (B f)) ∧
      ∀ v e x, x ∈ A v ∩ B e ↔ lo e = v ∧ x = a e ∨ hi e = v ∧ x = b e := by
  let u (f : D.drawing.E) := D.vertex (lo (D.edge.symm f))
  let v (f : D.drawing.E) := D.vertex (hi (D.edge.symm f))
  have hLink (f : D.drawing.E) : D.drawing.toGraph.IsLink f.val (u f).val (v f).val := by
    have h := drawing_clique_link D (hE (D.edge.symm f))
    rw [D.edge.apply_symm_apply] at h
    exact h
  obtain ⟨A,B,a,b,hA,hAA,hB,hBB,hAB⟩ := GM12.exists_source_disc_system hS D.drawing u v hLink
    (fun e h => (hLt (D.edge.symm e)).ne (D.vertex.injective h))
  refine ⟨fun i => A (D.vertex i), B ∘ D.edge,a ∘ D.edge,b ∘ D.edge,
    fun i => hA (D.vertex i),fun _ _ h => hAA _ _ (D.vertex.injective.ne h),
    fun e => hB (D.edge e),fun _ _ h => hBB _ _ (D.edge.injective.ne h),?_⟩
  intro i e x
  constructor
  · rintro ⟨hxA,hxB⟩
    have hx : x ∈ A (D.vertex i) ∩ ⋃ f, B f := ⟨hxA,mem_iUnion_of_mem (D.edge e) hxB⟩
    rw [hAB (D.vertex i)] at hx
    obtain ⟨⟨f,c⟩,hc,he⟩ := hx
    have hxF : x ∈ B f := by
      rw [← he]
      cases c
      · exact discBd_subset _ ((hB f).2.2 (Or.inr rfl))
      · exact discBd_subset _ ((hB f).2.2 (Or.inl rfl))
    have hf : f = D.edge e := by
      by_contra hn
      exact Set.disjoint_left.mp (hBB f (D.edge e) hn) hxF hxB
    subst f
    cases c
    · change v (D.edge e) = D.vertex i at hc
      exact Or.inr ⟨D.vertex.injective (by simpa only [v,Equiv.symm_apply_apply] using hc),he.symm⟩
    · change u (D.edge e) = D.vertex i at hc
      exact Or.inl ⟨D.vertex.injective (by simpa only [u,Equiv.symm_apply_apply] using hc),he.symm⟩
  · rintro (⟨hi,he⟩ | ⟨hi,he⟩)
    · refine ⟨?_,he ▸ discBd_subset _ ((hB (D.edge e)).2.2 (Or.inl rfl))⟩
      have hc : x ∈ GM12.edgeEndClass (fun q : D.drawing.E × Bool => if q.2 then a q.1 else b q.1)
          (fun q : D.drawing.E × Bool => if q.2 then u q.1 else v q.1) (D.vertex i) :=
        ⟨(D.edge e,true),by simpa [u] using congrArg D.vertex hi,he.symm⟩
      exact ((hAB (D.vertex i)).symm.subset hc).1
    · refine ⟨?_,he ▸ discBd_subset _ ((hB (D.edge e)).2.2 (Or.inr rfl))⟩
      have hc : x ∈ GM12.edgeEndClass (fun q : D.drawing.E × Bool => if q.2 then a q.1 else b q.1)
          (fun q : D.drawing.E × Bool => if q.2 then u q.1 else v q.1) (D.vertex i) :=
        ⟨(D.edge e,false),by simpa [v] using congrArg D.vertex hi,he.symm⟩
      exact ((hAB (D.vertex i)).symm.subset hc).1

private theorem ordered_edge_ends {e : CliqueEdge} {a b u v : Fin 6}
    (hab : a < b) (huv : u < v) (ha : e.val = s(a,b)) (hu : e.val = s(u,v)) :
    a = u ∧ b = v := by
  rcases Sym2.eq_iff.mp (ha.symm.trans hu) with h | ⟨rfl,rfl⟩
  · exact h
  · exact (lt_asymm hab huv).elim

private def coneEdge (i : Fin 5) : CliqueEdge :=
  ⟨s(i.castSucc,Fin.last 5),(Fin.castSucc_lt_last i).ne⟩

private def rootEdge (e : Fin 10) : CliqueEdge :=
  ⟨s((rootedFiveLower e).castSucc,(rootedFiveUpper e).castSucc),
    fun h => (show ∀ e, rootedFiveLower e ≠ rootedFiveUpper e by decide) e (Fin.castSucc_inj.mp h)⟩

private theorem coneEdge_injective : Function.Injective coneEdge := by
  intro i j h
  rcases Sym2.eq_iff.mp (congrArg (fun e : CliqueEdge => e.val) h) with h | h
  · exact Fin.castSucc_inj.mp h.1
  · exact ((Fin.castSucc_lt_last i).ne h.1).elim

private theorem rootEdge_injective : Function.Injective rootEdge := by
  intro i j he
  exact (show ∀ i j : Fin 10,
    s((rootedFiveLower i).castSucc,(rootedFiveUpper i).castSucc) =
    s((rootedFiveLower j).castSucc,(rootedFiveUpper j).castSucc) → i = j by decide)
    i j (congrArg (fun e : CliqueEdge => e.val) he)

private theorem coneEdge_ne_rootEdge (i : Fin 5) (e : Fin 10) : coneEdge i ≠ rootEdge e := by
  intro he
  rcases Sym2.eq_iff.mp (congrArg (fun e : CliqueEdge => e.val) he) with h | h
  · exact (Fin.castSucc_lt_last _).ne h.2.symm
  · exact (Fin.castSucc_lt_last _).ne h.2.symm

/-- A clique drawing on a closed surface gives a source for the
eleven-disc prescription. The cone disc is enlarged through its five
incident edge discs, so it has exactly the five desired root contacts. -/
theorem exists_rooted_five_contact_source_of_clique_six {s : SurfaceKind} [T2Space s.Space]
    [ConnectedSpace s.Space] (hS : IsClosedSurface s.Space) (D : SimpleDrawing s (clique 6)) :
    ∃ (R : Set s.Space) (B : Fin 10 → Set s.Space)
      (root : Fin 5 → s.Space) (p q : Fin 10 → s.Space),
      IsClosedDisc R ∧ (∀ i, IsClosedDisc (B i) ∧ p i ≠ q i ∧ {p i,q i} ⊆ discBd (B i)) ∧
      (∀ i, Disjoint R (B i)) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      Function.Injective root ∧ (∀ v, root v ∈ discBd R) ∧
      GM12.IsTopologicallyFeasible (Fin.cases R B) (rootedFiveContact root p q) := by
  classical
  choose lo hi hE hLt using exists_oriented_clique_ends
  obtain ⟨A,B,a,b,hA,hBags,hB,hEdges,hContact⟩ :=
    exists_clique_vertex_edge_discs hS D lo hi hE hLt
  have hPort (i : Fin 5) : lo (coneEdge i) = i.castSucc ∧ hi (coneEdge i) = Fin.last 5 :=
    ordered_edge_ends (hLt _) (Fin.castSucc_lt_last i) (hE _) rfl
  have hSite (e : Fin 10) : lo (rootEdge e) = (rootedFiveLower e).castSucc ∧
      hi (rootEdge e) = (rootedFiveUpper e).castSucc :=
    ordered_edge_ends (hLt _)
      ((show ∀ e, rootedFiveLower e < rootedFiveUpper e by decide) e) (hE _) rfl
  have hJoint (i : Fin 5) : A (Fin.last 5) ∩ B (coneEdge i) = {b (coneEdge i)} := by
    ext x
    rw [hContact,(hPort i).1,(hPort i).2]
    constructor
    · rintro (⟨h,_⟩ | ⟨_,h⟩)
      · exact ((Fin.castSucc_lt_last i).ne h).elim
      · exact h
    · intro h
      exact Or.inr ⟨rfl,h⟩
  let Z := (⋃ i : Fin 5, A i.castSucc) ∪ ⋃ e : Fin 10, B (rootEdge e)
  have hZ : IsClosed Z :=
    (isClosed_iUnion_of_finite fun (i : Fin 5) => (hA i.castSucc).isClosed).union
      (isClosed_iUnion_of_finite fun (e : Fin 10) => (hB (rootEdge e)).1.isClosed)
  have hJointsOff (i : Fin 5) : b (coneEdge i) ∉ Z := by
    intro hz
    have hIn : b (coneEdge i) ∈ A (Fin.last 5) ∩ B (coneEdge i) :=
      (hJoint i).symm ▸ mem_singleton _
    rcases hz with hz | hz
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      exact Set.disjoint_left.mp (hBags (Fin.castSucc_lt_last j).ne.symm) hIn.1 hj
    · obtain ⟨e,he⟩ := mem_iUnion.mp hz
      exact Set.disjoint_left.mp (hEdges (coneEdge_ne_rootEdge i e)) hIn.2 he
  have hBdJoin (i : Fin 5) : b (coneEdge i) ∈ discBd (A 5) ∩ discBd (B (coneEdge i)) :=
    (GM12.disc_boundaries_inter_of_singleton_intersection hS (hA (Fin.last 5))
      (hB (coneEdge i)).1 (hJoint i)).1
  obtain ⟨R,hR,_,_,hRZ,hRBd⟩ := GM12.exists_finite_join_preserving_contacts
    hS (A (Fin.last 5)) univ (B ∘ coneEdge) (b ∘ coneEdge) (hA (Fin.last 5))
    isOpen_univ (subset_univ _)
    Finset.univ Z hZ (fun i _ => (hB (coneEdge i)).1)
    (fun i _ j _ hij => hEdges (coneEdge_injective.ne hij))
    (fun i _ => hJoint i) (fun i _ => (hBdJoin i).1) (fun i _ => (hBdJoin i).2)
    (fun _ _ => subset_univ _) (fun i _ => hJointsOff i)
  have hRZ' : R ∩ Z = (A (Fin.last 5) ∪ ⋃ i : Fin 5, B (coneEdge i)) ∩ Z := by
    simpa only [Finset.mem_univ,iUnion_true,Function.comp_apply] using hRZ
  have hRootAt (i : Fin 5) : A i.castSucc ∩ R = {a (coneEdge i)} := by
    have hPortAt : a (coneEdge i) ∈ A i.castSucc ∩ B (coneEdge i) :=
      (hContact i.castSucc (coneEdge i) _).mpr (Or.inl ⟨(hPort i).1,rfl⟩)
    ext x
    constructor
    · rintro ⟨hxA,hxR⟩
      have hxZ : x ∈ Z := Or.inl (mem_iUnion_of_mem i hxA)
      have hxStar := ((hRZ').subset ⟨hxR,hxZ⟩).1
      rcases hxStar with hx | hx
      · exact (Set.disjoint_left.mp (hBags (Fin.castSucc_lt_last i).ne) hxA hx).elim
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        have hm := (hContact i.castSucc (coneEdge j) x).mp ⟨hxA,hj⟩
        rw [(hPort j).1,(hPort j).2] at hm
        rcases hm with hm | hm
        · exact hm.2.trans (congrArg (fun k => a (coneEdge k)) (Fin.castSucc_inj.mp hm.1))
        · exact ((Fin.castSucc_lt_last i).ne hm.1.symm).elim
    · rintro rfl
      have hz : a (coneEdge i) ∈ Z := Or.inl (mem_iUnion_of_mem i hPortAt.1)
      exact ⟨hPortAt.1,((hRZ').symm.subset
        ⟨Or.inr (mem_iUnion_of_mem i hPortAt.2),hz⟩).1⟩
  have hRDisj (e : Fin 10) : Disjoint R (B (rootEdge e)) := by
    refine Set.disjoint_left.mpr ?_
    intro x hxR hxE
    have hxZ : x ∈ Z := Or.inr (mem_iUnion_of_mem e hxE)
    rcases ((hRZ').subset ⟨hxR,hxZ⟩).1 with h | h
    · have hx := (hContact (Fin.last 5) (rootEdge e) x).mp ⟨h,hxE⟩
      rw [(hSite e).1,(hSite e).2] at hx
      rcases hx with hx | hx <;> exact (Fin.castSucc_lt_last _).ne hx.1
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact Set.disjoint_left.mp (hEdges (coneEdge_ne_rootEdge i e)) hi hxE
  have hRootBd (i : Fin 5) : a (coneEdge i) ∈ discBd R := by
    apply hRBd
    have ha : a (coneEdge i) ∈ discBd (B (coneEdge i)) := (hB (coneEdge i)).2.2 (Or.inl rfl)
    have hPortAt : a (coneEdge i) ∈ A i.castSucc ∩ B (coneEdge i) :=
      (hContact i.castSucc (coneEdge i) _).mpr (Or.inl ⟨(hPort i).1,rfl⟩)
    exact ⟨Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,ha⟩),
      Or.inl (mem_iUnion_of_mem i hPortAt.1)⟩
  have hRootInj : Function.Injective (a ∘ coneEdge) := by
    intro i j he
    change a (coneEdge i) = a (coneEdge j) at he
    by_contra hn
    have hI := discBd_subset _ ((hB (coneEdge i)).2.2 (Or.inl rfl))
    have hJ := discBd_subset _ ((hB (coneEdge j)).2.2 (Or.inl rfl))
    exact Set.disjoint_left.mp (hEdges (coneEdge_injective.ne hn)) hI (he.symm ▸ hJ)
  refine ⟨R,B ∘ rootEdge,a ∘ coneEdge,a ∘ rootEdge,b ∘ rootEdge,hR,
    fun e => hB (rootEdge e),hRDisj,fun _ _ h => hEdges (rootEdge_injective.ne h),
    hRootInj,hRootBd,?_⟩
  refine ⟨fun i => A i.castSucc,fun i => hA i.castSucc,
    fun _ _ h => hBags (fun he => h (Fin.castSucc_inj.mp he)),?_⟩
  intro i
  have hFamily : (⋃ (j : Fin 11), Fin.cases R (B ∘ rootEdge) j) =
      R ∪ ⋃ e : Fin 10, B (rootEdge e) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      cases j using Fin.cases with
      | zero => exact Or.inl hj
      | succ j => exact Or.inr (mem_iUnion_of_mem j hj)
    · rintro (hx | hx)
      · exact mem_iUnion_of_mem 0 hx
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact mem_iUnion_of_mem j.succ hj
  rw [hFamily,inter_union_distrib_left,hRootAt,rootedFiveContact]
  congr 1
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨e,he⟩ := mem_iUnion.mp hy
    have hm := (hContact i.castSucc (rootEdge e) x).mp ⟨hx,he⟩
    rw [(hSite e).1,(hSite e).2] at hm
    rcases hm with hm | hm
    · exact ⟨(e,true),Fin.castSucc_inj.mp hm.1,hm.2.symm⟩
    · exact ⟨(e,false),Fin.castSucc_inj.mp hm.1,hm.2.symm⟩
  · rintro ⟨⟨e,c⟩,he,hx⟩
    cases c
    · have hm := (hContact i.castSucc (rootEdge e) x).mpr
        (Or.inr ⟨(hSite e).2.trans (congrArg Fin.castSucc he),hx.symm⟩)
      exact ⟨hm.1,mem_iUnion_of_mem e hm.2⟩
    · have hm := (hContact i.castSucc (rootEdge e) x).mpr
        (Or.inl ⟨(hSite e).1.trans (congrArg Fin.castSucc he),hx.symm⟩)
      exact ⟨hm.1,mem_iUnion_of_mem e hm.2⟩

/-- The eleven-disc source prescription exists on the projective
plane. -/
theorem exists_projective_rooted_five_contact_source :
    ∃ (R : Set SurfaceKind.projective.Space) (B : Fin 10 → Set SurfaceKind.projective.Space)
      (root : Fin 5 → SurfaceKind.projective.Space) (p q : Fin 10 → SurfaceKind.projective.Space),
      IsClosedDisc R ∧ (∀ i, IsClosedDisc (B i) ∧ p i ≠ q i ∧ {p i,q i} ⊆ discBd (B i)) ∧
      (∀ i, Disjoint R (B i)) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      Function.Injective root ∧ (∀ v, root v ∈ discBd R) ∧
      GM12.IsTopologicallyFeasible (Fin.cases R B) (rootedFiveContact root p q) := by
  have : ConnectedSpace SurfaceKind.projective.Space := by
    change ConnectedSpace (Quotient (Relation.EqvGen.setoid projectiveSide))
    infer_instance
  obtain ⟨D⟩ := ProjectiveSquareMesh.projective_has_clique_six_embedding
  exact exists_rooted_five_contact_source_of_clique_six ProjectiveCharts.projective_isClosedSurface D

end

end Paper2.Surfaces
