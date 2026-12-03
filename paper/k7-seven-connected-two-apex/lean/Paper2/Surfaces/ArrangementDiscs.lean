module

public import Paper2.Surfaces.ArrangementLocalisation
public import Paper2.Surfaces.VortexCollarZones
import GraphMinor.Surface.DiscGrow
import GraphMinor.GM11.Walks
import GraphMinor.GM11.CitedResults
import GraphMinor.Surface.PlaneOrientation

/-! Society representatives and their localisation in disjoint collars. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor SimpleGraph Set Surface Topology GM14

namespace ApexSegregation

variable {V I : Type} {G : SimpleGraph V} {A : Set V} (S : ApexSegregation G A I)

/-- The drawn society discs, their cyclic boundary orders and their
representing atoms in the linked drawing, as in Dvořák–Thomas §2.6. -/
structure Placed (ordinary : Set I) (s : SurfaceKind) extends S.LinkedDrawing ordinary s where
  disc : I → Set s.Space
  point : V → s.Space
  order : I → GM09.CyclicPerm V
  covers_vertices : ∀ x ∉ A, ∃ i, x ∈ (S.society i).verts
  disc_closed : ∀ i, IsClosedDisc (disc i)
  boundary_eq : ∀ i, (order i).bar = S.boundary i
  boundary_points : ∀ i, point '' S.boundary i ⊆ subBd (disc i)
  natural_order : ∀ i, IsNaturalOrderFrom point (order i) (subBd (disc i))
  disc_inter : ∀ ⦃i j⦄, i ≠ j → disc i ∩ disc j ⊆ point '' (S.boundary i ∩ S.boundary j)
  point_injective : InjOn point (⋃ i, S.boundary i)
  point_drawn : ∀ x : vertices, point x.val = (drawing.vertex x).val
  edge_inside : ∀ e, closure (drawing.edge e).val ⊆ disc (owner e)
  linked_connected : ∀ i ∈ ordinary, (S.society i).coe.Connected
  linked : ∀ i ∈ ordinary,
    ∃ M : MinorModel (⊤ : SimpleGraph (S.boundary i)) (S.society i).coe,
      ∀ x : S.boundary i, (⟨x.val,S.boundary_subset i x.property⟩ :
        (S.society i).verts) ∈ M.bag x
  repr : I → Set s.Space
  atom : ∀ i, repr i ∈ drawing.drawing.A
  repr_ordinary : ∀ i ∈ ordinary,
    (∃ x, S.boundary i = {x} ∧ repr i = {point x}) ∨
    ((S.boundary i).ncard = 2 ∧ ∀ e, owner e = i → repr i = (drawing.edge e).val) ∨
    ((S.boundary i).ncard = 3 ∧ repr i ∈ drawing.drawing.R ∧ repr i ⊆ disc i ∧
      frontier (repr i) = ⋃ e, ⋃ (_ : owner e = i), closure (drawing.edge e).val)
  repr_distinguished : ∀ i ∉ ordinary,
    repr i ∈ drawing.drawing.R ∧ discInt (disc i) ⊆ repr i

namespace Placed

variable {S} {ordinary : Set I} {s : SurfaceKind} (P : S.Placed ordinary s)

/-- Only a society contained in a designated inner disc can have an
ordinary cell interior after localisation. -/
theorem ordinary_verts_eq_boundary_of_uncovered [Finite V] {J : Type} {major : Set V}
    (hConn : IsSevenConnected G) (hMajor : major.ncard ≤ 2) (hMajorA : major ⊆ A)
    (τ : RespectfulTangle P.drawing.drawing) (hOrder : 4 ≤ τ.order) (Λ : J → Set s.Space)
    (hFit : ∀ a ∈ A \ major, ∀ i, (∃ x ∈ (S.society i).verts, G.Adj x a) →
      ∃ j, P.disc i ⊆ Λ j) {i : I} (hi : i ∈ ordinary)
    (hOutside : ∀ j, ¬ P.disc i ⊆ Λ j) : (S.society i).verts = S.boundary i := by
  have hSmall : (S.boundary i).ncard ≤ 3 := by
    rcases P.repr_ordinary i hi with ⟨x,hB,_⟩ | ⟨hB,_⟩ | ⟨hB,_,_,_⟩
    · rw [hB,ncard_singleton]
      decide
    · omega
    · omega
  refine S.verts_eq_boundary_of_small_cell hConn hMajor hMajorA
    (hOrder.trans (P.toLinkedDrawing.order_le_ncard_linked_boundary τ)) i hSmall ?_
  intro x hx a ha hxa
  obtain ⟨j,hj⟩ := hFit a ha i ⟨x,hx.1,hxa⟩
  exact hOutside j hj

/-- All the edges of a linked cell lie in the closure of its representing
atom. The singleton case has no edges. -/
theorem edge_in_closure_repr (e : P.Edge) :
    closure (P.drawing.edge e).val ⊆ closure (P.repr (P.owner e)) := by
  rcases P.repr_ordinary (P.owner e) (P.ordinary_owner e) with
    ⟨v,hB,_⟩ | ⟨_,hE⟩ | ⟨_,_,_,hF⟩
  · have hL := mem_singleton_iff.mp (hB ▸ (P.ends e).1)
    have hR := mem_singleton_iff.mp (hB ▸ (P.ends e).2)
    exact (P.graph.loopless e (Subtype.ext (hL.trans hR.symm))).elim
  · rw [hE e rfl]
  · intro p hp
    exact frontier_subset_closure (hF.symm ▸ mem_iUnion₂.mpr ⟨e,rfl,hp⟩)

/-- A collar enclosing the closure of a society's representative
contains its entire disc, provided the rim is part of the linked drawing. -/
theorem disc_subset_of_closure_repr [Finite V] [T2Space s.Space] {i : I} {Λ : Set s.Space}
    (hOpen : IsOpen Λ) (hRim : frontier Λ ⊆ P.drawing.drawing.U)
    (hRepr : closure (P.repr i) ⊆ Λ) : P.disc i ⊆ Λ := by
  classical
  by_cases hi : i ∈ ordinary
  · have hNodeOfMultiple {x : V} (hx : x ∈ S.boundary i)
        (hSize : 1 < (S.boundary i).ncard) : P.point x ∈ closure (P.repr i) := by
      obtain ⟨y,hy,hne⟩ := exists_ne_of_one_lt_ncard hSize x
      let u : P.vertices := ⟨x,(P.vertex_mem x).mpr ⟨i,hi,hx⟩⟩
      let v : P.vertices := ⟨y,(P.vertex_mem y).mpr ⟨i,hi,hy⟩⟩
      obtain ⟨e,⟨hOwner,hEnds⟩,_⟩ := P.each_pair u v hi hx hy
        (fun h => hne (congrArg Subtype.val h).symm)
      have hEdge := P.edge_in_closure_repr e
      rw [hOwner] at hEdge
      apply hEdge
      change P.point u.val ∈ closure (P.drawing.edge e).val
      rw [P.point_drawn u, P.drawing.incident]
      exact Sym2.mem_iff.mp (hEnds.symm ▸ Sym2.mem_mk_left u v)
    have hNodes : P.point '' S.boundary i ⊆ closure (P.repr i) := by
      rintro p ⟨x,hx,rfl⟩
      rcases P.repr_ordinary i hi with ⟨v,hB,hR⟩ | hPair | hTri
      · have hxv := mem_singleton_iff.mp (hB ▸ hx)
        rw [hR,hxv]
        exact subset_closure (mem_singleton _)
      · exact hNodeOfMultiple hx (by rw [hPair.1]; decide)
      · exact hNodeOfMultiple hx (by rw [hTri.1]; decide)
    have hBoundaryIn (j : I) : P.point '' S.boundary j ⊆ P.disc j := by
      intro x hx
      have h := P.boundary_points j hx
      exact ((P.disc_closed j).isClosed.closure_eq ▸ h.1 : x ∈ P.disc j)
    have hDis : Disjoint (P.disc i) (frontier Λ) := by
      refine Set.disjoint_left.mpr ?_
      intro x hx hxb
      have hOut : x ∉ Λ := by
        rw [frontier, hOpen.interior_eq] at hxb
        exact hxb.2
      have hContact (j : I) (hxj : x ∈ P.disc j) (hne : i ≠ j) : False := by
        obtain ⟨v,hv,rfl⟩ := P.disc_inter hne ⟨hx,hxj⟩
        exact hOut (hRepr (hNodes ⟨v,hv.1,rfl⟩))
      have hxU := hRim hxb
      rw [P.drawing.drawing.U_eq] at hxU
      rcases hxU with hxV | hxE
      · let v := P.drawing.vertex.symm ⟨x,hxV⟩
        have hv : P.point v.val = x := (P.point_drawn v).trans
          (congrArg Subtype.val (P.drawing.vertex.apply_symm_apply ⟨x,hxV⟩))
        obtain ⟨j,_,hj⟩ := (P.vertex_mem v.val).mp v.property
        by_cases hij : i = j
        · subst j
          exact hOut (hv ▸ hRepr (hNodes ⟨v.val,hj,rfl⟩))
        · exact hContact j (hv ▸ hBoundaryIn j ⟨v.val,hj,rfl⟩) hij
      · obtain ⟨e,he,hxe⟩ := mem_iUnion₂.mp hxE
        let f := P.drawing.edge.symm ⟨e,he⟩
        have hf : (P.drawing.edge f).val = e := congrArg Subtype.val
          (P.drawing.edge.apply_symm_apply ⟨e,he⟩)
        have hxf : x ∈ closure (P.drawing.edge f).val := hf.symm ▸ hxe
        by_cases hif : i = P.owner f
        · have hEdge := P.edge_in_closure_repr f hxf
          rw [← hif] at hEdge
          exact hOut (hRepr hEdge)
        · exact hContact (P.owner f) (P.edge_inside f hxf) hif
    have hCover : P.disc i ⊆ Λ ∪ interior Λᶜ := by
      have hCompl : (frontier Λ)ᶜ = Λ ∪ interior Λᶜ := by
        simpa only [hOpen.interior_eq] using (compl_frontier_eq_union_interior (s := Λ))
      rw [← hCompl]
      exact fun _ hx hb => Set.disjoint_left.mp hDis hx hb
    have hMeet : (P.disc i ∩ Λ).Nonempty := by
      have hNonempty : (S.boundary i).Nonempty := by
        rcases P.repr_ordinary i hi with ⟨x,hB,_⟩ | ⟨hB,_⟩ | ⟨hB,_,_,_⟩
        · exact ⟨x,hB.symm ▸ mem_singleton _⟩
        · exact nonempty_of_ncard_ne_zero (by omega)
        · exact nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨x,hx⟩ := hNonempty
      exact ⟨P.point x,hBoundaryIn i ⟨x,hx,rfl⟩,hRepr (hNodes ⟨x,hx,rfl⟩)⟩
    exact (P.disc_closed i).isPathConnected.isConnected.isPreconnected.subset_left_of_subset_union
      hOpen isOpen_interior (disjoint_compl_right.mono_right interior_subset) hCover hMeet
  · exact (P.disc_closed i).subset_closure_discInt.trans
      ((closure_mono (P.repr_distinguished i hi).2).trans hRepr)

end Placed
end ApexSegregation

/-- The least number of vertices whose deletion makes the graph drawable
on the specified surface. -/
noncomputable def surfaceApexNumber {U : Type} (F : SimpleGraph U) (s : SurfaceKind) : ℕ :=
  sInf {n | ∃ X : Set U, X.ncard = n ∧ HasSurfaceEmbedding s (delete F X)}

/-- Dvořák–Thomas, *List-coloring apex-minor-free graphs*, Lemma 32
(arXiv:1401.1399v2, p. 39), in the finite simple graph setting. -/
def DT2014_32Statement : Prop :=
  ∀ {U : Type} [Finite U] (H : SimpleGraph U) (s : SurfaceKind) [T1Space s.Space] (a k : ℕ)
    (f : ℕ → ℕ), Monotone f → (∀ t, 1 ≤ f t) → ∃ θ : ℕ,
    ∀ {V I : Type} [Finite V] [Finite I] {G : SimpleGraph V} {A : Set V}
      {S : ApexSegregation G A I} {ordinary : Set I} (P : S.Placed ordinary s),
      A.ncard ≤ a → ordinaryᶜ.ncard ≤ k →
      ∀ (τ : RespectfulTangle P.drawing.drawing) (d : Set s.Space → Set s.Space → ℕ),
        HasTangleMetric P.drawing.drawing τ.order τ.orientation d → θ ≤ τ.order →
        (∀ i ∉ ordinary, ∀ j ∉ ordinary, i ≠ j → θ ≤ d (P.repr i) (P.repr j)) →
        ¬ IsMinor H G →
        ∃ (t : ℕ) (major : Set V) (reps : Set I), t ≤ θ ∧ major ⊆ A ∧
          major.ncard ≤ surfaceApexNumber H s - 1 ∧
          ordinaryᶜ ⊆ reps ∧ reps.ncard ≤ k + 2*a*edgeCount H ∧
          (∀ a ∈ A \ major, ∀ i, (∃ x ∈ (S.society i).verts, G.Adj x a) →
            ∃ j ∈ reps, d (P.repr i) (P.repr j) < t) ∧
          (∀ i ∈ reps, ∀ j ∈ reps, i ≠ j → f t ≤ d (P.repr i) (P.repr j))

namespace ApexSegregation.Placed

/-- Place all societies that meet non-major apex neighbourhoods strictly
inside the innermost retained collar. All original distinguished societies
also lie there, each in its own collar. The collars beyond the first may be
used without amalgamating any society into a larger vortex. -/
theorem exists_localised_collars (hDT : DT2014_32Statement)
    {U : Type} [Finite U] (H : SimpleGraph U) (s : SurfaceKind)
    [T2Space s.Space] [ConnectedSpace s.Space] (hS : IsClosedSurface s.Space)
    (a k n : ℕ) :
    ∃ θ : ℕ, ∀ {V I : Type} [Finite V] [Finite I] {G : SimpleGraph V} {A : Set V}
      {S : ApexSegregation G A I} {ordinary : Set I} (P : S.Placed ordinary s),
      A.ncard ≤ a → ordinaryᶜ.ncard ≤ k →
      ∀ (τ : RespectfulTangle P.drawing.drawing) (d : Set s.Space → Set s.Space → ℕ),
        HasTangleMetric P.drawing.drawing τ.order τ.orientation d → θ + 5 + 7*(n+1) ≤ τ.order →
        (∀ i ∉ ordinary, ∀ j ∉ ordinary, i ≠ j → θ ≤ d (P.repr i) (P.repr j)) →
        ¬ IsMinor H G →
        ∃ (t : ℕ) (major : Set V) (reps : Set I) (Λ : reps → Fin (n+2) → Set s.Space),
          t ≤ θ ∧ major ⊆ A ∧ major.ncard ≤ surfaceApexNumber H s - 1 ∧
          ordinaryᶜ ⊆ reps ∧ reps.ncard ≤ k + 2*a*edgeCount H ∧
          (∀ i l, IsLambdaZoneAround P.drawing.drawing d (max 2 t+2+7*l.val)
            (P.repr i.val) (Λ i l)) ∧
          (∀ i l m, l < m → closure (Λ i l) ⊆ Λ i m) ∧
          (Pairwise fun i j => Disjoint (closure (Λ i (Fin.last (n+1))))
            (closure (Λ j (Fin.last (n+1))))) ∧
          (∀ i l, (P.drawing.drawing.interSet (subBd (Λ i l))).IsCircuit) ∧
          (∀ i : reps, i.val ∉ ordinary → P.disc i.val ⊆ Λ i (Fin.succ 0)) ∧
          (∀ a ∈ A \ major, ∀ i, (∃ x ∈ (S.society i).verts, G.Adj x a) →
            ∃ j : reps, P.disc i ⊆ Λ j (Fin.succ 0)) := by
  let f (t : ℕ) := 2*(max 2 t + 2 + 7*(n+1)) + 1
  have hf : Monotone f := by
    intro x y h
    have h' : max 2 x ≤ max 2 y := max_le_max_left _ h
    dsimp only [f]
    omega
  obtain ⟨θ,hθ⟩ := hDT H s a k f hf (fun t => by dsimp only [f]; omega)
  refine ⟨θ,?_⟩
  intro V I _ _ G A S ordinary P hA hk τ d hMetric hOrder hDist hNo
  obtain ⟨t,major,reps,ht,hMajor,hSize,hReps,hCount,hNear,hFar⟩ :=
    hθ P hA hk τ d hMetric (by omega) hDist hNo
  let r := max 2 t
  have hr : r ≤ θ + 2 := max_le (by omega) (ht.trans (Nat.le_add_right _ _))
  obtain ⟨Λ,hZones,hCover,hNest,hDis,hCycles⟩ := exists_separated_vortex_collars_from hS
    hMetric (fun i : reps => P.repr i.val) (fun i => P.atom i.val) (n := n+1)
    (le_max_left 2 t) (by omega) (by
      intro i j hij
      have h := hFar i.val i.property j.val j.property (fun h => hij (Subtype.ext h))
      dsimp only [f] at h
      omega)
  have hFit (i : I) (j : reps) (hRepr : P.repr i ⊆ Λ j 0) :
      P.disc i ⊆ Λ j (Fin.succ 0) := by
    have hZ := hZones j (Fin.succ 0)
    apply P.disc_subset_of_closure_repr hZ.isOpenDisc.1
    · rw [← Surface.subBd_eq_frontier (Λ j (Fin.succ 0))]
      exact hZ.bd_subset_U
    · exact (closure_mono hRepr).trans (hNest j 0 (Fin.succ 0) (Nat.zero_lt_succ 0))
  refine ⟨t,major,reps,Λ,ht,hMajor,hSize,hReps,hCount,hZones,hNest,hDis,hCycles,?_,?_⟩
  · intro i _
    exact hFit i.val i (hZones i 0).z_subset
  · intro x hx i hi
    obtain ⟨j,hj,hij⟩ := hNear x hx i hi
    let j' : reps := ⟨j,hj⟩
    have hSymm : d (P.repr j) (P.repr i) = d (P.repr i) (P.repr j) := by
      obtain ⟨_,K,ins,_,_,hEq⟩ := hMetric
      rw [hEq _ (P.atom j) _ (P.atom i), hEq _ (P.atom i) _ (P.atom j)]
      exact GM11.tangleMetric_comm P.drawing.drawing K ins τ.order (P.repr j) (P.repr i)
    apply Exists.intro j'
    apply hFit i j'
    apply hCover j' 0 (P.repr i) (P.atom i)
    change d (P.repr j) (P.repr i) < max 2 t
    rw [hSymm]
    exact hij.trans_le (le_max_right 2 t)

end ApexSegregation.Placed

end Paper2.Surfaces
