module

public import Paper2.Surfaces.Drawings
public import Paper2.Surfaces.RootedPrefixes
public import GraphMinor.GM12.Defs
import GraphMinor.GM12.Section4FiniteBoundaryDisc
import GraphMinor.GM11.Walks

/-! Transfer the five connected subdrawings in the surface linkage theorem
to a labelled clique model and extend the model through the cleared disc. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface Set SimpleGraph

/-- The root disc in the cleared face meets the drawing precisely at
the prescribed finite set of rim vertices. -/
theorem exists_empty_disc_at_rim_vertices {s : SurfaceKind} [T2Space s.Space]
    {Γ : Drawing s.Space} {B N : Set s.Space}
    (hB : IsClosedDisc B) (hInside : Γ.U ∩ B ⊆ discBd B)
    (hN : N ⊆ Γ.V ∩ discBd B) (hNonempty : N.Nonempty) :
    ∃ Δ, IsClosedDisc Δ ∧ Δ ⊆ B ∧ Γ.U ∩ Δ = N ∧ Γ.V ∩ discBd Δ = N := by
  obtain ⟨Δ, hΔ, hSub, hRim, hMarks⟩ := GM12.exists_disc_touching_finite_boundary_set
    hB (hN.trans inter_subset_right) (Γ.finite_V.subset (hN.trans inter_subset_left)) hNonempty
  have hMeet : Γ.U ∩ Δ = N := by
    refine Subset.antisymm (fun x hx => hRim.subset ⟨hx.2, hInside ⟨hx.1, hSub hx.2⟩⟩) ?_
    intro x hx
    exact ⟨Γ.V_subset_U (hN hx).1, (hRim.symm.subset hx).1⟩
  refine ⟨Δ, hΔ, hSub, hMeet, Subset.antisymm ?_ (fun x hx => ⟨(hN hx).1, hMarks hx⟩)⟩
  intro x hx
  exact hMeet.subset ⟨Γ.V_subset_U hx.1, discBd_subset Δ hx.2⟩

theorem subdrawing_edge_adj_or_eq {s : SurfaceKind} {V : Type} {F : SimpleGraph V}
    (D : SimpleDrawing s F) {H : Drawing s.Space} (hH : H.IsSubdrawing D.drawing)
    {e : Set s.Space} {x y : V} (h : H.toGraph.IsLink e (D.vertex x).val (D.vertex y).val) :
    x = y ∨ F.Adj x y := by
  by_cases hne : x = y
  · exact Or.inl hne
  have he : e ∈ D.drawing.E := hH.2 h.edge_mem
  let f := D.edge.symm ⟨e, he⟩
  have hf : D.edge f = ⟨e, he⟩ := D.edge.apply_symm_apply _
  have hmem (z : V) (hz : (D.vertex z).val ∈ ({(D.vertex x).val, (D.vertex y).val} : Set s.Space)) :
      z ∈ f.val := by
    apply (D.incident z f).mp
    rw [hf]
    exact (show (D.vertex z).val ∈ closure e ∩ H.V from h.2.2.2.symm ▸ hz).1
  have hEnds := (Sym2.mem_and_mem_iff hne).mp
    ⟨hmem x (mem_insert _ _), hmem y (mem_insert_of_mem _ rfl)⟩
  exact Or.inr ((mem_edgeSet (G := F)).mp (hEnds ▸ f.property))

private theorem connected_of_subdrawing {s : SurfaceKind} {V : Type} {F : SimpleGraph V}
    (D : SimpleDrawing s F) {H : Drawing s.Space} (hH : H.IsSubdrawing D.drawing)
    (hConn : GM12.IsConnectedDrawing H) (hx : H.V.Nonempty) :
    (F.induce {x | (D.vertex x).val ∈ H.V}).Connected := by
  let B := {x | (D.vertex x).val ∈ H.V}
  let label (p : H.V) : B :=
    ⟨D.vertex.symm ⟨p.val, hH.1 p.property⟩, by
      change (D.vertex (D.vertex.symm ⟨p.val, hH.1 p.property⟩)).val ∈ H.V
      rw [D.vertex.apply_symm_apply]
      exact p.property⟩
  have hLabel (p : H.V) : (D.vertex (label p).val).val = p.val :=
    congrArg Subtype.val (D.vertex.apply_symm_apply _)
  have hWalk {a b : s.Space} (W : GraphWalk H.toGraph a b) (ha : a ∈ H.V) (hb : b ∈ H.V) :
      (F.induce B).Reachable (label ⟨a, ha⟩) (label ⟨b, hb⟩) := by
    induction W with
    | nil _ => exact .rfl
    | @cons a c _ e h W ih =>
      have hh : H.toGraph.IsLink e (D.vertex (label ⟨a, ha⟩).val).val
          (D.vertex (label ⟨c, h.right_mem⟩).val).val := by
        rw [hLabel, hLabel]
        exact h
      rcases subdrawing_edge_adj_or_eq D hH hh with heq | hAdj
      · rw [Subtype.ext heq]
        exact ih h.right_mem hb
      · exact (show (F.induce B).Adj (label ⟨a,ha⟩) (label ⟨c,h.right_mem⟩) from hAdj).reachable.trans
          (ih h.right_mem hb)
  let : Nonempty B := ⟨label ⟨hx.some, hx.some_mem⟩⟩
  refine ⟨?_⟩
  intro u v
  obtain ⟨W⟩ := hConn (D.vertex u.val).val u.property (D.vertex v.val).val v.property
  simpa [label] using hWalk W u.property v.property

/-- Use the five pieces in a subdrawing together with the ten witness edges.
Every bag stays on vertices of the subdrawing. -/
theorem rooted_five_from_connecting_subdrawings_in {V : Type} {F : SimpleGraph V}
    (D : SimpleDrawing .projective F) {H : Drawing SurfaceKind.projective.Space}
    (hH : H.IsSubdrawing D.drawing) {Z : Set SurfaceKind.projective.Space}
    {contact : Fin 5 → Set SurfaceKind.projective.Space}
    (hLink : GM12.HasConnectingSubdrawings H Z contact)
    (root : Fin 5 → V) (hRoot : ∀ i, (D.vertex (root i)).val ∈ contact i)
    (hAdj : ∀ i j, i ≠ j → ∃ u v, F.Adj u v ∧
      (D.vertex u).val ∈ contact i ∧ (D.vertex v).val ∈ contact j) :
    ∃ M : MinorModel (clique 5) F, ∀ i, root i ∈ M.bag i ∧
      ∀ x ∈ M.bag i, (D.vertex x).val ∈ H.V := by
  obtain ⟨pieces, hSub, hConn, hDisj, hContact⟩ := hLink
  have hV (i : Fin 5) : contact i ⊆ (pieces i).V := (hContact i) ▸ inter_subset_left
  have hr (i : Fin 5) : (D.vertex (root i)).val ∈ (pieces i).V := hV i (hRoot i)
  refine ⟨{ bag := fun i => {x | (D.vertex x).val ∈ (pieces i).V}
            connected := fun i => connected_of_subdrawing D ((hSub i).trans hH) (hConn i) ⟨_, hr i⟩
            disjoint := fun i j hij => Set.disjoint_left.mpr (fun _ hi hj =>
              Set.disjoint_left.mp (hDisj i j hij) hi hj)
            contact := ?_ }, fun i => ⟨hr i,fun _ hx => (hSub i).1 hx⟩⟩
  intro i j hij
  obtain ⟨u, v, huv, hi, hj⟩ := hAdj i j hij.ne
  exact ⟨u, hV i hi, v, hV j hj, huv⟩

/-- Use the connecting pieces and the witness edges in the same drawing. -/
theorem rooted_five_from_connecting_subdrawings {V : Type} {F : SimpleGraph V}
    (D : SimpleDrawing .projective F) {Z : Set SurfaceKind.projective.Space}
    {contact : Fin 5 → Set SurfaceKind.projective.Space}
    (hLink : GM12.HasConnectingSubdrawings D.drawing Z contact)
    (root : Fin 5 → V) (hRoot : ∀ i, (D.vertex (root i)).val ∈ contact i)
    (hAdj : ∀ i j, i ≠ j → ∃ u v, F.Adj u v ∧
      (D.vertex u).val ∈ contact i ∧ (D.vertex v).val ∈ contact j) :
    ∃ M : MinorModel (clique 5) F, ∀ i, root i ∈ M.bag i := by
  obtain ⟨M, hM⟩ := rooted_five_from_connecting_subdrawings_in D
    (Drawing.IsSubdrawing.refl _) hLink root hRoot hAdj
  exact ⟨M, fun i => (hM i).1⟩

/-- Add the five interior prefixes to the model in the cleared drawing.
The sixth start stays outside both the cleared graph and the prefixes. -/
theorem rooted_five_of_cleared_linkage {V : Type} {F : SimpleGraph V} {R : Set V}
    (D : SimpleDrawing .projective (F.induce R)) {Z : Set SurfaceKind.projective.Space}
    {contact : Fin 5 → Set SurfaceKind.projective.Space}
    (hLink : GM12.HasConnectingSubdrawings D.drawing Z contact)
    (root : Fin 5 → R) (hRoot : ∀ i, (D.vertex (root i)).val ∈ contact i)
    (hAdj : ∀ i j, i ≠ j → ∃ u v, (F.induce R).Adj u v ∧
      (D.vertex u).val ∈ contact i ∧ (D.vertex v).val ∈ contact j)
    {start : Fin 5 → V} (lead : ∀ i, F.Walk (start i) (root i).val)
    (hDisj : Pairwise fun i j => Disjoint {x | x ∈ (lead i).support} {x | x ∈ (lead j).support})
    (hInterior : ∀ i x, x ∈ (lead i).support → x ∈ R → x = (root i).val)
    (sixth : V) (hSixth : sixth ∉ R) (hAvoid : ∀ i, sixth ∉ (lead i).support) :
    ∃ M : MinorModel (clique 5) F, ∀ i, start i ∈ M.bag i ∧ sixth ∉ M.bag i := by
  obtain ⟨N, hr⟩ := rooted_five_from_connecting_subdrawings D hLink root hRoot hAdj
  let f := (SimpleGraph.Embedding.induce (G := F) R).toHom
  let M := N.comp (MinorModel.ofHom f Subtype.val_injective)
  have hBag (i) (x : V) : x ∈ M.bag i ↔ ∃ v ∈ N.bag i, x = v.val := Iff.rfl
  refine rooted_five_of_prefixes M lead (fun i => (hBag i _).mpr ⟨root i, hr i, rfl⟩) hDisj
    (fun {i j} hij => Set.disjoint_left.mpr ?_) sixth (fun i => ⟨?_, hAvoid i⟩)
  · intro x hx hm
    obtain ⟨v, hv, rfl⟩ := (hBag j x).mp hm
    have heq : v = root i := Subtype.ext (hInterior i v.val hx v.property)
    exact Set.disjoint_left.mp (N.disjoint hij) (hr i) (heq ▸ hv)
  · rintro hm
    obtain ⟨v, _, rfl⟩ := (hBag i sixth).mp hm
    exact hSixth v.property

end Paper2.Surfaces
