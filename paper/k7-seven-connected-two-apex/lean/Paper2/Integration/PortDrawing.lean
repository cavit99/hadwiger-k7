module

public import Paper2.Integration.PortArcGeometry
public import Paper2.Integration.ApexPorts
public import Paper2.Integration.SurfaceModels
public import Paper2.Surfaces.ArrangementDiscs
import GraphMinor.GM19.Section6Tri
import GraphMinor.GM11.Fan
import GraphMinor.GM11.Section4c

@[expose] public section

namespace Paper2.Integration

open GraphMinor Surface Set Surfaces SimpleGraph

private theorem IsGraph.add_isolated {X : Type} [TopologicalSpace X] {V : Set X}
    {E : Set (Set X)} (hG : IsGraph V E) {x : X} (hx : x ∉ gr V E) :
    IsGraph (insert x V) E where
  fin := hG.fin.insert x
  fine := hG.fine
  edge e he := by
    obtain ⟨u, v, huv, hL, hends⟩ := hG.edge e he
    exact ⟨u, v, huv, hL, (inter_insert_of_notMem (fun h => hx (Or.inr ⟨e, he, h⟩))).trans hends⟩
  disj e he f hf hne := (hG.disj e he f hf hne).trans (subset_insert x V)

private theorem exists_floating_arc {X : Type} [TopologicalSpace X] [T2Space X] [Nonempty X]
    (hX : IsClosedSurface X) {V : Set X} {E : Set (Set X)} (hG : IsGraph V E) :
    ∃ L u v, u ≠ v ∧ IsLineWithEnds L u v ∧ Disjoint L (gr V E) := by
  obtain ⟨x, _, hx⟩ := GM11.exists_notMem_U (Γ := hG.toDrawing) hX isOpen_univ univ_nonempty
  obtain ⟨γ, hγ, hi, _, hγG⟩ := exists_arc_with_start_in_open
    hX hG.isClosed_gr.isOpen_compl hx
  exact ⟨range γ, γ 0, γ 1, hi.ne zero_ne_one,
    GM11.isLineWithEnds_range ⟨γ, hγ⟩ hi, Set.disjoint_left.mpr (fun _ hu => hγG hu)⟩

private structure PartialDrawing {V E : Type} (s : SurfaceKind) (first last : E → V)
    (P : Set V) (Q : Set E) where
  point : V → s.Space
  edge : E → Set s.Space
  point_inj : InjOn point P
  edge_inj : InjOn edge Q
  graph : IsGraph (point '' P) (edge '' Q)
  ends : ∀ e ∈ Q, first e ∈ P ∧ last e ∈ P
  incidence : ∀ e ∈ Q, edge e ∩ point '' P = {point (first e), point (last e)}

namespace PartialDrawing

variable {s : SurfaceKind} {V E : Type} {first last : E → V} {P : Set V} {Q : Set E}

private theorem extend (T : PartialDrawing s first last P Q) [T2Space s.Space]
    [Nonempty s.Space] (hS : IsClosedSurface s.Space) {e : E} (he : e ∉ Q)
    (hne : first e ≠ last e) (hlast : last e ∉ P) :
    Nonempty (PartialDrawing s first last (insert (first e) (insert (last e) P)) (insert e Q)) := by
  classical
  let oldV := T.point '' P
  let oldE := T.edge '' Q
  let body := gr oldV oldE
  obtain ⟨L, x, y, hxy, hL, hY, hX, hcap⟩ :
      ∃ L x y, x ≠ y ∧ IsLineWithEnds L x y ∧ y ∉ body ∧
        (if first e ∈ P then x = T.point (first e) else x ∉ body) ∧
        L ∩ body ⊆ {x} := by
    by_cases hfirst : first e ∈ P
    · obtain ⟨γ, hγ, hi, h0, hav⟩ := exists_pendant_arc hS T.graph ⟨_, hfirst, rfl⟩
      have hn : γ 0 ≠ γ 1 := hi.ne zero_ne_one
      refine ⟨range γ, γ 0, γ 1, hn, GM11.isLineWithEnds_range ⟨γ, hγ⟩ hi,
        fun hy => hn ((h0.trans (hav ⟨mem_range_self 1, hy⟩).symm)), ?_, ?_⟩
      · simpa only [ite_eq_left hfirst] using h0
      · rw [h0]
        exact hav
    · obtain ⟨L, x, y, hxy, hL, hsep⟩ := exists_floating_arc hS T.graph
      refine ⟨L, x, y, hxy, hL, Set.disjoint_left.mp hsep hL.right_mem, ?_, ?_⟩
      · simpa only [ite_eq_right hfirst] using Set.disjoint_left.mp hsep hL.left_mem
      · exact fun _ hz => (Set.disjoint_left.mp hsep hz.1 hz.2).elim
  let point (v : V) := if v = first e then x else if v = last e then y else T.point v
  let edge (f : E) := if f = e then L else T.edge f
  have point_first : point (first e) = x := ite_eq_left rfl
  have point_last : point (last e) = y := by simp [point, hne.symm]
  have point_old {v : V} (hv : v ∈ P) : point v = T.point v := by
    by_cases h : v = first e
    · subst v
      rw [point_first]
      simpa only [ite_eq_left hv] using hX
    · simp only [point, ite_eq_right h, ite_eq_right (show v ≠ last e from fun eq => hlast (eq ▸ hv))]
  have edge_old {f : E} (hf : f ∈ Q) : edge f = T.edge f :=
    ite_eq_right (show f ≠ e from fun eq => he (eq ▸ hf))
  have edge_new : edge e = L := ite_eq_left rfl
  have v_image : point '' (insert (first e) (insert (last e) P)) = insert x (insert y oldV) := by
    simp only [image_insert_eq, point_first, point_last]
    exact congrArg (insert x ∘ insert y) (image_congr (fun _ hv => point_old hv))
  have e_image : edge '' insert e Q = insert L oldE := by
    rw [image_insert_eq, edge_new]
    exact congrArg (insert L) (image_congr (fun _ hf => edge_old hf))
  have x_old : x ∈ oldV ∨ x ∉ body := by
    by_cases hf : first e ∈ P
    · simp only [ite_eq_left hf] at hX
      exact Or.inl ⟨_, hf, hX.symm⟩
    · simp only [ite_eq_right hf] at hX
      exact Or.inr hX
  have hGY := IsGraph.add_isolated T.graph hY
  have hGXY : IsGraph (insert x (insert y oldV)) oldE := by
    rcases x_old with hx | hx
    · rw [insert_eq_of_mem (show x ∈ insert y oldV from Or.inr hx)]
      exact hGY
    · apply IsGraph.add_isolated hGY
      rw [show gr (insert y oldV) oldE = insert y body from insert_union]
      exact fun h => h.elim hxy hx
  have hLcap : L ∩ gr (insert x (insert y oldV)) oldE = {x,y} := by
    rw [show gr (insert x (insert y oldV)) oldE = insert x (insert y body) by
      simp only [gr, insert_union, body]]
    apply Subset.antisymm
    · exact fun _ h => h.2.elim Or.inl (fun he' => he'.elim Or.inr (fun hc => Or.inl (hcap ⟨h.1, hc⟩)))
    · rintro _ (rfl | rfl)
      · exact ⟨hL.left_mem, Or.inl rfl⟩
      · exact ⟨hL.right_mem, Or.inr (Or.inl rfl)⟩
  have old_not_y {v : V} (hv : v ∈ P) : T.point v ≠ y :=
    fun eq => hY (Or.inl ⟨v, hv, eq⟩)
  have from_first {v : V} (hv : v ∈ P) (h : x = T.point v) : first e = v := by
    by_cases hf : first e ∈ P
    · simp only [ite_eq_left hf] at hX
      exact T.point_inj hf hv (hX.symm.trans h)
    · simp only [ite_eq_right hf] at hX
      exact (hX (Or.inl ⟨v, hv, h.symm⟩)).elim
  refine ⟨⟨point, edge, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u hu v hv eq
    rcases hu with rfl | rfl | hu <;> rcases hv with rfl | rfl | hv
    · rfl
    · exact (hxy (point_first.symm.trans (eq.trans point_last))).elim
    · exact from_first hv (point_first.symm.trans (eq.trans (point_old hv)))
    · exact (hxy (point_first.symm.trans (eq.symm.trans point_last))).elim
    · rfl
    · exact (old_not_y hv ((point_old hv).symm.trans (eq.symm.trans point_last))).elim
    · exact (from_first hu (point_first.symm.trans (eq.symm.trans (point_old hu)))).symm
    · exact (old_not_y hu ((point_old hu).symm.trans (eq.trans point_last))).elim
    · exact T.point_inj hu hv ((point_old hu).symm.trans (eq.trans (point_old hv)))
  · have old_not_L {f : E} (hf : f ∈ Q) : T.edge f ≠ L :=
      fun eq => hY (Or.inr ⟨L, ⟨f, hf, eq⟩, hL.right_mem⟩)
    intro f hf g hg eq
    rcases hf with rfl | hf <;> rcases hg with rfl | hg
    · rfl
    · exact (old_not_L hg ((edge_old hg).symm.trans (eq.symm.trans edge_new))).elim
    · exact (old_not_L hf ((edge_old hf).symm.trans (eq.trans edge_new))).elim
    · exact T.edge_inj hf hg ((edge_old hf).symm.trans (eq.trans (edge_old hg)))
  · rw [v_image, e_image]
    exact (hGXY.add_arc hxy hL (Or.inl rfl) (Or.inr (Or.inl rfl)) hLcap).1
  · intro f hf
    rcases hf with rfl | hf
    · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨Or.inr (Or.inr (T.ends f hf).1), Or.inr (Or.inr (T.ends f hf).2)⟩
  · intro f hf
    rw [v_image]
    rcases hf with rfl | hf
    · rw [edge_new, point_first, point_last]
      apply Subset.antisymm
      · exact fun _ h => hLcap ▸ (show _ ∈ L ∩ gr (insert x (insert y oldV)) oldE from
          ⟨h.1, Or.inl h.2⟩)
      · rintro _ (rfl | rfl)
        · exact ⟨hL.left_mem, Or.inl rfl⟩
        · exact ⟨hL.right_mem, Or.inr (Or.inl rfl)⟩
    · rw [edge_old hf, point_old (T.ends f hf).1, point_old (T.ends f hf).2]
      have hmem {z : s.Space} (hz : z ∈ T.edge f) : z ∈ body :=
        Or.inr ⟨T.edge f, ⟨f, hf, rfl⟩, hz⟩
      rw [← T.incidence f hf]
      refine Subset.antisymm (fun _ h => ⟨h.1, ?_⟩) (fun _ h => ⟨h.1, Or.inr (Or.inr h.2)⟩)
      rcases h.2 with rfl | rfl | hv
      · exact x_old.elim id (fun hx => (hx (hmem h.1)).elim)
      · exact (hY (hmem h.1)).elim
      · exact hv

end PartialDrawing


open GM19 in
private theorem initialPartialDrawing {V E : Type} {s : SurfaceKind} [T2Space s.Space]
    [Nonempty s.Space] {first last : E → V} {P : Set V} {Q : Set E}
    (D : LabelledDrawing s (fun (v : P) (e : Q) => v.val = first e.val ∨ v.val = last e.val))
    (hne : ∀ e, first e ≠ last e)
    (hEnds : ∀ e ∈ Q, first e ∈ P ∧ last e ∈ P) :
    Nonempty (PartialDrawing s first last P Q) := by
  classical
  let point (v : V) := if h : v ∈ P then (D.vertex ⟨v,h⟩).val else Classical.choice inferInstance
  let edge (e : E) := if h : e ∈ Q then closure (D.edge ⟨e,h⟩).val else ∅
  have pv {v : V} (h : v ∈ P) : point v = (D.vertex ⟨v,h⟩).val := dite_eq_left h
  have pe {e : E} (h : e ∈ Q) : edge e = closure (D.edge ⟨e,h⟩).val := dite_eq_left h
  have v_image : point '' P = D.drawing.V := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [pv hv]
      exact (D.vertex ⟨v,hv⟩).property
    · intro hz
      let v := D.vertex.symm ⟨z,hz⟩
      exact ⟨v, v.property, (pv v.property).trans
        (congrArg Subtype.val (D.vertex.apply_symm_apply ⟨z,hz⟩))⟩
  have e_image : edge '' Q = closure '' D.drawing.E := by
    ext K
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨_, (D.edge ⟨e,he⟩).property, (pe he).symm⟩
    · rintro ⟨K, hK, rfl⟩
      let e := D.edge.symm ⟨K,hK⟩
      exact ⟨e, e.property, (pe e.property).trans
        (congrArg (closure ∘ Subtype.val) (D.edge.apply_symm_apply ⟨K,hK⟩))⟩
  refine ⟨⟨point, edge, ?_, ?_, ?_, hEnds, ?_⟩⟩
  · intro u hu v hv h
    rw [pv hu, pv hv] at h
    exact congrArg Subtype.val (D.vertex.injective (Subtype.ext h))
  · intro e he f hf h
    rw [pe he, pe hf] at h
    have h' : (D.edge ⟨e,he⟩).val = (D.edge ⟨f,hf⟩).val := by
      rw [← D.drawing.closure_diff_V (D.edge ⟨e,he⟩).property,
        ← D.drawing.closure_diff_V (D.edge ⟨f,hf⟩).property, h]
    exact congrArg Subtype.val (D.edge.injective (Subtype.ext h'))
  · rw [v_image, e_image]
    apply isGraph_of_loopFree
    intro c hc
    let e := D.edge.symm ⟨c,hc⟩
    have he : (D.edge e).val = c := congrArg Subtype.val (D.edge.apply_symm_apply ⟨c,hc⟩)
    let u : P := ⟨first e, (hEnds e e.property).1⟩
    let v : P := ⟨last e, (hEnds e e.property).2⟩
    rcases D.drawing.edge_cond c hc with ⟨x,y,hxy,hcap,hL⟩ | ⟨x, hx, _⟩
    · exact ⟨x, y, hxy, (tilde_eq_inter_V D.drawing hc).trans hcap, hL⟩
    · have mem_u : (D.vertex u).val ∈ closure c ∩ D.drawing.V :=
        ⟨he ▸ (D.incident u e).mpr (Or.inl rfl), (D.vertex u).property⟩
      have mem_v : (D.vertex v).val ∈ closure c ∩ D.drawing.V :=
        ⟨he ▸ (D.incident v e).mpr (Or.inr rfl), (D.vertex v).property⟩
      rw [hx] at mem_u mem_v
      exact (hne e (congrArg Subtype.val (D.vertex.injective
        (Subtype.ext ((mem_singleton_iff.mp mem_u).trans (mem_singleton_iff.mp mem_v).symm))))).elim
  · intro e he
    rw [v_image, pe he, pv (hEnds e he).1, pv (hEnds e he).2]
    ext z
    constructor
    · intro hz
      let u := D.vertex.symm ⟨z,hz.2⟩
      have hu : (D.vertex u).val = z := congrArg Subtype.val (D.vertex.apply_symm_apply ⟨z,hz.2⟩)
      have hInc := (D.incident u ⟨e,he⟩).mp (hu.symm ▸ hz.1)
      exact hInc.elim (fun eq => Or.inl (hu.symm.trans (congrArg (Subtype.val ∘ D.vertex)
        (Subtype.ext eq)))) (fun eq => Or.inr (hu.symm.trans (congrArg
          (Subtype.val ∘ D.vertex) (Subtype.ext eq))))
    · rintro (rfl | rfl)
      · exact ⟨(D.incident _ _).mpr (Or.inl rfl), (D.vertex _).property⟩
      · exact ⟨(D.incident _ _).mpr (Or.inr rfl), (D.vertex _).property⟩

open GM19 in
private noncomputable def completedDrawing {V E : Type} {s : SurfaceKind} [T2Space s.Space]
    {first last : E → V} (T : PartialDrawing s first last univ univ) :
    LabelledDrawing s (fun v e => v = first e ∨ v = last e) where
  drawing := T.graph.toDrawing
  vertex := Equiv.ofBijective (fun v => ⟨T.point v, ⟨v, mem_univ _, rfl⟩⟩) ⟨
    fun _ _ h => T.point_inj (mem_univ _) (mem_univ _) (congrArg Subtype.val h),
    fun ⟨_, v, _, hv⟩ => ⟨v, Subtype.ext hv⟩⟩
  edge := Equiv.ofBijective (fun e =>
    ⟨T.edge e \ (T.point '' univ), by
      change _ ∈ arcComponentsIn (gr (T.point '' univ) (T.edge '' univ) \ (T.point '' univ))
      rw [IsGraphD.arcComponents_eq T.graph]
      exact ⟨_, ⟨e, mem_univ _, rfl⟩, rfl⟩⟩) ⟨by
      intro e f h
      have h' := congrArg (closure ∘ Subtype.val) h
      change closure (T.edge e \ _) = closure (T.edge f \ _) at h'
      rw [IsGraphD.closure_diff T.graph ⟨e, mem_univ _, rfl⟩,
        IsGraphD.closure_diff T.graph ⟨f, mem_univ _, rfl⟩] at h'
      exact T.edge_inj (mem_univ _) (mem_univ _) h',
    by
      rintro ⟨K,hK⟩
      change K ∈ arcComponentsIn (gr (T.point '' univ) (T.edge '' univ) \ (T.point '' univ)) at hK
      rw [IsGraphD.arcComponents_eq T.graph] at hK
      obtain ⟨_,⟨e,_,rfl⟩,rfl⟩ := hK
      exact ⟨e,rfl⟩⟩
  incident := by
    intro v e
    change T.point v ∈ closure (T.edge e \ _) ↔ _
    rw [IsGraphD.closure_diff T.graph ⟨e, mem_univ _, rfl⟩]
    have hV : T.point v ∈ T.point '' (univ : Set V) := mem_image_of_mem _ (mem_univ _)
    have hIff : T.point v ∈ T.edge e ↔ T.point v ∈ T.edge e ∩ T.point '' univ :=
      ⟨fun h => ⟨h,hV⟩, fun h => h.1⟩
    rw [hIff, T.incidence e (mem_univ _)]
    exact or_congr
      ⟨fun h => T.point_inj (mem_univ _) (mem_univ _) h, congrArg T.point⟩
      ⟨fun h => T.point_inj (mem_univ _) (mem_univ _) h, congrArg T.point⟩


private theorem port_neighbour_unique {U : Type} {H : SimpleGraph U} {B : Set U}
    (p : ApexPort H B) {v w : ↥Bᶜ ⊕ ApexPort H B}
    (hv : (apexPortGraph H B).Adj (.inr p) v)
    (hw : (apexPortGraph H B).Adj (.inr p) w) : v = w := by
  cases v with
  | inl v =>
    have hv' : v.val = p.val.snd := hv
    cases w with
    | inl w =>
      have hw' : w.val = p.val.snd := hw
      exact congrArg Sum.inl (Subtype.ext (hv'.trans hw'.symm))
    | inr w =>
      have hw' : p.val.snd = w.val.fst := hw.2
      exact (v.property ((hv'.trans hw').symm ▸ w.property)).elim
  | inr v =>
    have hv' : p.val.fst = v.val.snd ∧ p.val.snd = v.val.fst := hv
    cases w with
    | inl w =>
      have hw' : w.val = p.val.snd := hw
      exact (w.property ((hw'.trans hv'.2).symm ▸ v.property)).elim
    | inr w =>
      have hw' : p.val.fst = w.val.snd ∧ p.val.snd = w.val.fst := hw
      exact congrArg Sum.inr (Subtype.ext (Dart.ext _ _
        (Prod.ext (hv'.2.symm.trans hw'.2) (hv'.1.symm.trans hw'.1))))

private theorem port_has_neighbour {U : Type} {H : SimpleGraph U} {B : Set U}
    (p : ApexPort H B) :
    ∃ v, (apexPortGraph H B).Adj (.inr p) v := by
  classical
  by_cases h : p.val.snd ∈ B
  · exact ⟨.inr ⟨p.val.symm,h⟩, ⟨rfl,rfl⟩⟩
  · exact ⟨.inl ⟨p.val.snd,h⟩,rfl⟩

/-- A drawing of the retained graph extends to the port graph by
inserting pendants and isolated matching edges. -/
theorem apexPort_hasSurfaceEmbedding {U : Type} [Finite U] {H : SimpleGraph U}
    {B : Set U} {s : SurfaceKind} (hOld : HasSurfaceEmbedding s (delete H B)) :
    HasSurfaceEmbedding s (apexPortGraph H B) := by
  classical
  let : T2Space s.Space := (surfaceKind_closed s).2.1
  let : Nonempty s.Space := (surfaceKind_connected s).toNonempty
  let : Fintype U := Fintype.ofFinite U
  obtain ⟨D⟩ := hOld
  let W := ↥Bᶜ ⊕ ApexPort H B
  let F := apexPortGraph H B
  let P : Set W := range Sum.inl
  let Q : Set F.edgeSet := {e | ∀ v ∈ e.val, v ∈ P}
  have hOrient (e : F.edgeSet) :
      ∃ u v : W, e.val = s(u,v) ∧ (e ∉ Q → v ∉ P) := by
    obtain ⟨x,y,he⟩ : ∃ x y, e.val = s(x,y) :=
      Sym2.inductionOn (f := fun z => ∃ x y, z = s(x,y)) e.val (fun u v => ⟨u,v,rfl⟩)
    by_cases hy : y ∈ P
    · refine ⟨y,x,he.trans Sym2.eq_swap,fun h hx => h ?_⟩
      intro z hz
      rw [he, Sym2.mem_iff] at hz
      exact hz.elim (fun eq => eq.symm ▸ hx) (fun eq => eq.symm ▸ hy)
    · exact ⟨x,y,he,fun _ => hy⟩
  choose first last hEq hFresh using hOrient
  have hne (e : F.edgeSet) : first e ≠ last e := by
    have h := e.property
    rw [hEq e, mem_edgeSet] at h
    exact h.ne
  have hOldEnds (e : F.edgeSet) (he : e ∈ Q) : first e ∈ P ∧ last e ∈ P :=
    ⟨he _ ((hEq e).symm ▸ Sym2.mem_iff.mpr (Or.inl rfl)),
      he _ ((hEq e).symm ▸ Sym2.mem_iff.mpr (Or.inr rfl))⟩
  let incl : delete H B ↪g F := ⟨⟨Sum.inl, Sum.inl_injective⟩, fun {_ _} => Iff.rfl⟩
  let vertex : ↥Bᶜ ≃ P := Equiv.ofInjective Sum.inl Sum.inl_injective
  have eIn (e : (delete H B).edgeSet) : incl.mapEdgeSet e ∈ Q := by
    intro v hv
    change v ∈ Sym2.map Sum.inl e.val at hv
    obtain ⟨u,_,rfl⟩ := Sym2.mem_map.mp hv
    exact ⟨u,rfl⟩
  let into (e : (delete H B).edgeSet) : Q := ⟨incl.mapEdgeSet e, eIn e⟩
  have hInto : Function.Bijective into := ⟨by
      intro e f h
      exact incl.mapEdgeSet.injective (congrArg Subtype.val h), by
      intro e
      obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hOldEnds e.val e.property
      have h : H.Adj u.val v.val := by
        have h := e.val.property
        rw [hEq e.val, mem_edgeSet, ← hu, ← hv] at h
        exact h
      refine ⟨⟨s(u,v), h⟩, Subtype.ext (Subtype.ext ?_)⟩
      change s(Sum.inl u,Sum.inl v) = e.val.val
      rw [hEq e.val, hu, hv]⟩
  let edge := Equiv.ofBijective into hInto
  let L : LabelledDrawing s (fun (v : P) (e : Q) => v.val = first e.val ∨ v.val = last e.val) :=
    ⟨D.drawing, vertex.symm.trans D.vertex, edge.symm.trans D.edge, by
      intro v e
      change (D.vertex (vertex.symm v)).val ∈ closure (D.edge (edge.symm e)).val ↔ _
      rw [D.incident, ← Sym2.mem_iff, ← hEq e.val]
      have he : Sym2.map Sum.inl (edge.symm e).val = e.val.val :=
        congrArg (fun f : Q => f.val.val) (edge.apply_symm_apply e)
      rw [← he, Sym2.mem_map]
      constructor
      · intro h
        exact ⟨vertex.symm v, h, congrArg Subtype.val (vertex.apply_symm_apply v)⟩
      · rintro ⟨u,hu,hv⟩
        have hu' := Sum.inl_injective (hv.trans
          (congrArg Subtype.val (vertex.apply_symm_apply v)).symm)
        exact hu' ▸ hu⟩
  let assigned (T : Set F.edgeSet) := P ∪ {v | ∃ e ∈ T, v ∈ e.val}
  have assigned_Q : assigned Q = P :=
    union_eq_left.mpr (fun _ ⟨e, he, hv⟩ => he _ hv)
  have new_last {e : F.edgeSet} {T : Set F.edgeSet} (he : e ∉ Q) (heT : e ∉ T) :
      last e ∉ assigned T := by
    rintro (hp | ⟨f, hft, hlast⟩)
    · exact hFresh e he hp
    · have hport : ∃ p, last e = Sum.inr p := by
        cases h : last e with
        | inl x => exact (hFresh e he ⟨x,h.symm⟩).elim
        | inr p => exact ⟨p,rfl⟩
      obtain ⟨p,hp⟩ := hport
      obtain ⟨v,hv⟩ := Sym2.mem_iff_exists.mp hlast
      have hef : e = f := by
        apply Subtype.ext
        rw [hEq e, hv, Sym2.eq_swap (a := last e) (b := v)]
        congr 1
        apply port_neighbour_unique p
        · have h := e.property
          rw [hEq e, mem_edgeSet, hp] at h
          exact h.symm
        · have h := f.property
          rw [hv, mem_edgeSet, hp] at h
          exact h
      exact heT (hef.symm ▸ hft)
  have hStep (T : Finset F.edgeSet) (e : F.edgeSet) :
      assigned (Q ∪ ↑(insert e T)) = insert (first e) (insert (last e) (assigned (Q ∪ ↑T))) := by
    ext v
    simp only [assigned, Finset.coe_insert, mem_union, mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (hp | ⟨f, (hQ | hfe | hf), hv⟩)
      · exact Or.inr (Or.inr (Or.inl hp))
      · exact Or.inr (Or.inr (Or.inr ⟨f,Or.inl hQ,hv⟩))
      · subst f
        rw [hEq e, Sym2.mem_iff] at hv
        exact hv.imp id Or.inl
      · exact Or.inr (Or.inr (Or.inr ⟨f,Or.inr hf,hv⟩))
    · rintro (rfl | rfl | hp | ⟨f,hf,hv⟩)
      · exact Or.inr ⟨e, Or.inr (Or.inl rfl),
          (hEq e).symm ▸ Sym2.mem_iff.mpr (Or.inl rfl)⟩
      · exact Or.inr ⟨e, Or.inr (Or.inl rfl),
          (hEq e).symm ▸ Sym2.mem_iff.mpr (Or.inr rfl)⟩
      · exact Or.inl hp
      · exact Or.inr ⟨f, hf.imp id Or.inr, hv⟩
  have drawPartial (T : Finset F.edgeSet) (hT : (↑T : Set F.edgeSet) ⊆ Qᶜ) :
      Nonempty (PartialDrawing s first last (assigned (Q ∪ ↑T)) (Q ∪ ↑T)) := by
    induction T using Finset.induction_on with
    | empty =>
      simpa only [Finset.coe_empty, union_empty, assigned_Q] using initialPartialDrawing L hne hOldEnds
    | insert e T he ih =>
      have hneQ : e ∉ Q := hT (Finset.mem_insert_self _ _)
      have hnot : e ∉ Q ∪ (↑T : Set F.edgeSet) := fun h => h.elim hneQ he
      obtain ⟨M⟩ := ih (fun _ h => hT (Finset.mem_insert_of_mem h))
      rw [hStep]
      have hset : Q ∪ (↑(insert e T) : Set F.edgeSet) = insert e (Q ∪ ↑T) := by
        rw [Finset.coe_insert, union_insert]
      rw [hset]
      exact M.extend (surfaceKind_closed s) hnot (hne e) (new_last hneQ hnot)
  let T := Qᶜ.toFinset
  have hAll : Q ∪ (↑T : Set F.edgeSet) = univ := by simp [T]
  have vAll : assigned univ = univ := by
    apply eq_univ_of_forall
    rintro (x | p)
    · exact Or.inl ⟨x,rfl⟩
    · obtain ⟨w,hw⟩ := port_has_neighbour p
      exact Or.inr ⟨⟨s(Sum.inr p,w),hw⟩,mem_univ _, Sym2.mem_iff.mpr (Or.inl rfl)⟩
  have ht := drawPartial T (by simp [T])
  rw [hAll, vAll] at ht
  obtain ⟨M⟩ := ht
  let N := completedDrawing M
  exact ⟨⟨N.drawing, N.vertex, N.edge, fun v e => by
    rw [N.incident, hEq e, Sym2.mem_iff]⟩⟩

/-- The least deletion size is attained by a set of vertices. -/
theorem surfaceApexNumber_attained {U : Type} (H : SimpleGraph U) (s : SurfaceKind) :
    ∃ B : Set U, B.ncard = surfaceApexNumber H s ∧ HasSurfaceEmbedding s (delete H B) := by
  let : T2Space s.Space := (surfaceKind_closed s).2.1
  let F := delete H (univ : Set U)
  have emptyV (v : ↥((univ : Set U)ᶜ)) : False := v.property (mem_univ _)
  have emptyE (e : F.edgeSet) : False := by
    have h : False := Sym2.inductionOn e.val (fun v _ => emptyV v)
    exact h
  let endPoint (e : F.edgeSet) : ↥((univ : Set U)ᶜ) := (emptyE e).elim
  let point (v : ↥((univ : Set U)ᶜ)) : s.Space := (emptyV v).elim
  let edge (e : F.edgeSet) : Set s.Space := (emptyE e).elim
  have hv : point '' (univ : Set ↥((univ : Set U)ᶜ)) = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun _ ⟨v,_,_⟩ => emptyV v)
  have he : edge '' (univ : Set F.edgeSet) = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun _ ⟨e,_,_⟩ => emptyE e)
  let M : PartialDrawing s endPoint endPoint univ univ :=
    ⟨point, edge, fun v => (emptyV v).elim, fun e => (emptyE e).elim,
      by rw [hv,he]; exact isGraph_empty, fun e => (emptyE e).elim,
      fun e => (emptyE e).elim⟩
  let D := completedDrawing M
  have emb : HasSurfaceEmbedding s F :=
    ⟨⟨D.drawing,D.vertex,D.edge,fun v => (emptyV v).elim⟩⟩
  exact Nat.sInf_mem (s := {n | ∃ B : Set U, B.ncard = n ∧ HasSurfaceEmbedding s (delete H B)})
    ⟨(univ : Set U).ncard, univ, rfl, emb⟩

end Paper2.Integration
