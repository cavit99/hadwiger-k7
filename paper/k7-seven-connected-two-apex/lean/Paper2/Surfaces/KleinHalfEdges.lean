module

public import Paper2.Surfaces.ArcDrawing
public import GraphMinor.GM11.Rotation

/-! The half-edges at a vertex of a labelled simple drawing are
indexed by the neighbours of that vertex. -/

public section

namespace Paper2.Surfaces

open GraphMinor GM11 Set Surface SimpleGraph

variable {s : SurfaceKind} {V : Type} {G : SimpleGraph V}

/-- Use the parametrisations of a labelled drawing to recover its
incidence labels on the geometric half-edges. -/
theorem SimpleDrawing.exists_parametrised_halfEdges (D : SimpleDrawing s G)
    (A : ArcLayout s (fun (v : V) (e : G.edgeSet) => v ∈ e.val))
    (hV : ∀ v, A.point v = (D.vertex v).val)
    (hE : ∀ e, A.openEdge e = (D.edge e).val) (v : V) :
    ∃ γ : Set s.Space → unitInterval → s.Space, EdgePar D.drawing γ ∧
      (∀ e, γ (D.edge e).val = A.arc e) ∧
      ∃ q : halfEdges D.drawing γ (D.vertex v).val ≃ G.neighborSet v,
        ∀ k, (D.edge ⟨s(v,(q k).val),(q k).property⟩).val = k.val.1 := by
  classical
  let γ (e : Set s.Space) : unitInterval → s.Space :=
    if he : e ∈ D.drawing.E then A.arc (D.edge.symm ⟨e,he⟩) else fun _ => A.point v
  have hγ (e : G.edgeSet) : γ (D.edge e).val = A.arc e := by
    simp only [γ,dite_eq_left (D.edge e).property,Subtype.coe_eta,Equiv.symm_apply_apply]
  have hPar : EdgePar D.drawing γ := by
    have hInfo (e : G.edgeSet) : Continuous (γ (D.edge e).val) ∧
        γ (D.edge e).val 0 ∈ D.drawing.V ∧ γ (D.edge e).val 1 ∈ D.drawing.V ∧
        InjOn (γ (D.edge e).val) (Ioo 0 1) ∧
        γ (D.edge e).val '' Ioo 0 1 = (D.edge e).val := by
      rw [hγ,A.at_first,A.at_last,hV,hV]
      have hIoo : Ioo (0 : unitInterval) 1 = arcInterior := rfl
      rw [hIoo]
      exact ⟨A.continuous e,(D.vertex _).property,(D.vertex _).property,
        (A.injective e).injOn,hE e⟩
    have hf (f : Set s.Space) (hf : f ∈ D.drawing.E) :
        Continuous (γ f) ∧ γ f 0 ∈ D.drawing.V ∧ γ f 1 ∈ D.drawing.V ∧
        InjOn (γ f) (Ioo 0 1) ∧ γ f '' Ioo 0 1 = f := by
      simpa only [Equiv.apply_symm_apply] using hInfo (D.edge.symm ⟨f,hf⟩)
    exact ⟨fun f hf' => (hf f hf').1,fun f hf' => (hf f hf').2.1,
      fun f hf' => (hf f hf').2.2.1,fun f hf' => (hf f hf').2.2.2.1,
      fun f hf' => (hf f hf').2.2.2.2⟩
  have hEnds (e : G.edgeSet) : e.val = s(A.first e,A.last e) :=
    Sym2.ext fun x => (A.incident x e).trans Sym2.mem_iff.symm
  let H := halfEdges D.drawing γ (D.vertex v).val
  let e (x : G.neighborSet v) : G.edgeSet := ⟨s(v,x.val),x.property⟩
  let mk (x : G.neighborSet v) : H := ⟨((D.edge (e x)).val, decide (A.last (e x) = v)), by
    have hx : v ∈ (e x).val := Sym2.mem_mk_left ..
    refine ⟨(D.edge (e x)).property,?_⟩
    rw [hγ]
    by_cases h : A.last (e x) = v
    · simp only [h, decide_true, endOf, ite_true, A.at_last, hV]
    · have hf := ((A.incident v (e x)).mp hx).resolve_right (Ne.symm h)
      simp only [h, decide_false, endOf, Bool.false_eq_true, ite_false, A.at_first, ← hf, hV]⟩
  have hInj : Function.Injective mk := by
    intro x y h
    have he : e x = e y := D.edge.injective (Subtype.ext
      (congrArg (fun k : H => k.val.1) h))
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with heq | ⟨hxy,_⟩
    · exact Subtype.ext heq.2
    · exact ((show G.Adj v y.val from y.property).ne hxy).elim
  have hSurj : Function.Surjective mk := by
    rintro ⟨⟨f,b⟩,hf,hv⟩
    let g := D.edge.symm ⟨f,hf⟩
    have hg : (D.edge g).val = f := congrArg Subtype.val (D.edge.apply_symm_apply _)
    change γ f (endOf b) = (D.vertex v).val at hv
    rw [← hg,hγ] at hv
    cases b
    · have hv' : A.first g = v := A.point.injective (by simpa only [endOf,
        Bool.false_eq_true,ite_false,A.at_first,hV] using hv)
      have he : g.val = s(v,A.last g) := hv' ▸ hEnds g
      have hAdj : G.Adj v (A.last g) := by
        change s(v,A.last g) ∈ G.edgeSet
        rw [← he]
        exact g.property
      let x : G.neighborSet v := ⟨A.last g,hAdj⟩
      have hx : e x = g := Subtype.ext he.symm
      refine ⟨x,Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact (congrArg (fun k => (D.edge k).val) hx).trans hg
      · change decide (A.last (e x) = v) = false
        rw [hx,decide_eq_false_iff_not]
        exact hAdj.ne.symm
    · have hv' : A.last g = v := A.point.injective (by simpa only [endOf,
        ite_true,A.at_last,hV] using hv)
      have he : g.val = s(v,A.first g) := (hv' ▸ hEnds g).trans (Sym2.eq_swap ..)
      have hAdj : G.Adj v (A.first g) := by
        change s(v,A.first g) ∈ G.edgeSet
        rw [← he]
        exact g.property
      let x : G.neighborSet v := ⟨A.first g,hAdj⟩
      have hx : e x = g := Subtype.ext he.symm
      refine ⟨x,Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact (congrArg (fun k => (D.edge k).val) hx).trans hg
      · change decide (A.last (e x) = v) = true
        simp only [hx,hv',decide_eq_true_eq]
  let Q := Equiv.ofBijective mk ⟨hInj,hSurj⟩
  refine ⟨γ,hPar,hγ,Q.symm,fun k => ?_⟩
  exact congrArg (fun i : H => i.val.1) (Q.apply_symm_apply k)

end Paper2.Surfaces
