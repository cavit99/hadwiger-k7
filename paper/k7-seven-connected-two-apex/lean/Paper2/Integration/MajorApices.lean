module

public import Paper2.Integration.ApexPorts
public import Paper2.Integration.DiscClustering
public import Paper2.Integration.SurfaceModels
public import Paper2.HighTangle.Dispersion
import GraphMinor.GM11.CitedResults

@[expose] public section

namespace Paper2.Integration

open GraphMinor SimpleGraph Surface Set Surfaces

/-- A parallel edge of the linked skeleton still induces one adjacency
between its two labelled ends. -/
def linkedSkeletonHom {V E : Type} {s : SurfaceKind} (C : LooplessMultigraph V E)
    (P : MultigraphDrawing s C) : P.drawing.toGraph.toSimpleGraph →g C.underlying where
  toFun := P.vertex.symm
  map_rel' := by
    intro x y hadj
    obtain ⟨hxy, e, he⟩ := hadj
    let x' : P.drawing.V := x
    let y' : P.drawing.V := y
    let f := P.edge.symm ⟨e, he.1⟩
    have hE : (P.edge f).val = e := congrArg Subtype.val (P.edge.apply_symm_apply ⟨e, he.1⟩)
    have left : (P.vertex.symm x') = C.left f ∨ (P.vertex.symm x') = C.right f := by
      apply (P.incident _ _).mp
      rw [P.vertex.apply_symm_apply, hE]
      have : x.val ∈ closure e ∩ P.drawing.V := he.2.2.2.symm ▸ mem_insert _ _
      exact this.1
    have right : (P.vertex.symm y') = C.left f ∨ (P.vertex.symm y') = C.right f := by
      apply (P.incident _ _).mp
      rw [P.vertex.apply_symm_apply, hE]
      have : y.val ∈ closure e ∩ P.drawing.V := he.2.2.2.symm ▸ mem_insert_of_mem _ rfl
      exact this.1
    have hne := P.vertex.symm.injective.ne (show x' ≠ y' from hxy)
    refine ⟨hne, ?_⟩
    rcases left with hL | hL <;> rcases right with hR | hR
    · exact (hne (hL.trans hR.symm)).elim
    · exact Or.inl ⟨f, hL.symm, hR.symm⟩
    · exact Or.inr ⟨f, hR.symm, hL.symm⟩
    · exact (hne (hL.trans hR.symm)).elim

/-- The rooted-minor argument for major apices, given a drawing of the
split target on the actual surface. The root for each port is chosen
from an ordinary linked cell touching its allocated apex. -/
theorem minor_of_major_apices {U : Type} [Finite U] {H : SimpleGraph U} {B : Set U}
    {s : SurfaceKind} (template : SimpleDrawing s (apexPortGraph H B)) :
    ∃ r : ℕ, 0 < r ∧
      ∀ {V I : Type} [Finite V] [Finite I] {G : SimpleGraph V} {A : Set V}
        {S : ApexSegregation G A I} {ordinary : Set I} (P : S.Placed ordinary s)
        (τ : RespectfulTangle P.drawing.drawing) (d : Set s.Space → Set s.Space → ℕ),
        letI : T2Space s.Space := (surfaceKind_closed s).2.1
        GM14.HasTangleMetric P.drawing.drawing τ.order τ.orientation d →
        r ≤ τ.order →
        ∀ a : B ↪ A, (∀ x : B, IsMajorApex S ordinary (fun i j => d (P.repr i) (P.repr j))
          r (2 * edgeCount H) (a x).val) →
        IsMinor H G := by
  classical
  let : T2Space s.Space := (surfaceKind_closed s).2.1
  let : ConnectedSpace s.Space := surfaceKind_connected s
  let D := simpleGraphDrawingOfIncidence template.drawing template.vertex template.edge template.incident
  obtain ⟨η, hη, plant⟩ := ExtDT2014.DT2014_27 (surfaceKind_closed s) D
  let R := η + 4
  let r := 2 * R + 1
  refine ⟨r, by dsimp only [r]; omega, ?_⟩
  intro V I _ _ G A S ordinary P τ d hm horder a hmajor
  let δ (i j : I) := d (P.repr i) (P.repr j)
  obtain ⟨_, hself, _, hsymm, htri, _, _⟩ :=
    GM11.gm15_theorem_9_1 P.drawing.drawing τ.order τ.orientation d
      (surfaceKind_closed s) (surfaceKind_connected s) hm
  choose C hCcard hOrd hAdj hFar using hmajor
  let : Fintype U := Fintype.ofFinite U
  let : Fintype (ApexPort H B) := Fintype.ofFinite (ApexPort H B)
  let e := (Fintype.equivFin (ApexPort H B)).symm
  let owner (p : ApexPort H B) : B := ⟨p.val.fst, p.property⟩
  let supply (i : Fin (Fintype.card (ApexPort H B))) : Set I := C (owner (e i))
  have hcount : ∀ i, Fintype.card (ApexPort H B) ≤ (supply i).ncard := by
    intro i
    change _ ≤ (↑(C (owner (e i))) : Set I).ncard
    rw [Set.ncard_coe_finset, hCcard, ← Nat.card_eq_fintype_card]
    exact apexPort_card_le H B
  have hspace : ∀ i, HighTangle.Separated δ (2 * R + 1) (supply i) :=
    fun i _ hu _ hv hne => hFar (owner (e i)) _ hu _ hv hne
  obtain ⟨selection, hSelected, hSeparation⟩ := HighTangle.choose_dispersed_roots δ R (by dsimp only [R]; omega)
    (fun i => hself _ (P.atom i)) (fun i j => hsymm _ (P.atom i) _ (P.atom j))
    (fun i j l => htri _ (P.atom i) _ (P.atom j) _ (P.atom l)) supply hcount hspace
  let cell (p : ApexPort H B) := selection (e.symm p)
  have hcell p : cell p ∈ C (owner p) := by
    simpa only [supply, cell, e.apply_symm_apply, Finset.mem_coe] using hSelected (e.symm p)
  have cellOrd p : cell p ∈ ordinary := hOrd (owner p) (hcell p)
  obtain ⟨L, hLout, _, hLcover⟩ := linkedSkeleton_covers_ordinary P
  choose x hx hxa using fun p => hAdj (owner p) _ (hcell p)
  choose v hv hbag using fun p => hLcover _ (cellOrd p) _ (hx p)
  let z (p : ApexPort H B) := (P.drawing.vertex (v p)).val
  have zd (p : ApexPort H B) : d {z p} (P.repr (cell p)) ≤ 2 :=
    ordinary_boundary_distance (surfaceKind_closed s) (surfaceKind_connected s)
      P τ d hm (cellOrd p) (v p) (hv p)
  have za (p : ApexPort H B) : ({z p} : Set s.Space) ∈ P.drawing.drawing.A :=
    Or.inl (Or.inl ⟨z p, (P.drawing.vertex (v p)).property, rfl⟩)
  have zFar (p q : ApexPort H B) (hne : p ≠ q) : η ≤ d {z p} {z q} := by
    have h₁ := htri _ (P.atom (cell p)) _ (za p) _ (P.atom (cell q))
    have h₂ := htri _ (za p) _ (za q) _ (P.atom (cell q))
    rw [hsymm _ (P.atom (cell p)) _ (za p)] at h₁
    have h₃ := hSeparation (e.symm.injective.ne hne)
    change R ≤ δ (cell p) (cell q) at h₃
    dsimp only [δ, R] at h₃
    have hp := zd p
    have hq := zd q
    omega
  let W := (↥Bᶜ ⊕ ApexPort H B)
  let right : ApexPort H B → W := Sum.inr
  let rightEquiv := Equiv.ofInjective right Sum.inr_injective
  let f (p : Set.range right) : P.drawing.drawing.V := P.drawing.vertex (v (rightEquiv.symm p))
  have hfar (p q : Set.range right) (hpq : p ≠ q) : η ≤ d {(f p).val} {(f q).val} :=
    zFar _ _ (rightEquiv.symm.injective.ne hpq)
  have hord : η ≤ τ.order := by dsimp only [r, R] at horder; omega
  obtain ⟨M, hM⟩ := plant P.drawing.drawing τ.order τ.orientation d hm hord (Set.range right) f hfar
  let geom := linkedSkeletonHom P.graph P.drawing
  have hGeom : Function.Injective geom := P.drawing.vertex.symm.injective
  let lifted := (M.comp (MinorModel.ofHom geom hGeom)).comp L
  have houtside : ∀ p, lifted.bag p ⊆ Aᶜ := by
    rintro p x ⟨i, _, hx⟩
    exact hLout i hx
  refine minor_of_apexPort_model a lifted houtside (fun p => ?_)
  have hp := hM (rightEquiv p)
  change f (rightEquiv p) ∈ M.bag (.inr p) at hp
  have hRoot : P.drawing.vertex (v p) ∈ M.bag (.inr p) := by
    simpa only [f, rightEquiv.symm_apply_apply] using hp
  refine ⟨x p, ⟨v p, ⟨P.drawing.vertex (v p), hRoot, ?_⟩, hbag p⟩, (hxa p).symm⟩
  change v p = P.drawing.vertex.symm (P.drawing.vertex (v p))
  exact (P.drawing.vertex.symm_apply_apply (v p)).symm

end Paper2.Integration
