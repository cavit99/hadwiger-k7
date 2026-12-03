module

public import GraphMinor.GM09.PlanarNests
import GraphMinor.Surface.EdgeLoop
import GraphMinor.Surface.Fan
public import Paper2.HighTangle.AnnulusExcursion

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM09.PlanarNests
open Set

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S]

omit [T2Space S] in
/-- The initial vertex lies on the drawn path. -/
theorem path_start_mem {P : Drawing S} {a b : S} (h : P.IsPathBetween a b) : a ∈ P.V := by
  obtain ⟨W, _, hV, _⟩ := h
  rw [hV]
  exact W.start_mem_support

private theorem subdrawing_append {H : Drawing S} {a v b : S}
    (L : GraphWalk H.toGraph a v) (R : GraphWalk H.toGraph v b) :
    (walkDrawing H L).IsSubdrawing (walkDrawing H (L.append R)) ∧
      (walkDrawing H R).IsSubdrawing (walkDrawing H (L.append R)) := by
  constructor <;> constructor
  · simp only [walkDrawing_V, GraphWalk.mem_support_append]
    exact fun _ h => Or.inl h
  · simp only [walkDrawing_E, GraphWalk.edges_append, List.mem_append]
    exact fun _ h => Or.inl h
  · simp only [walkDrawing_V, GraphWalk.mem_support_append]
    exact fun _ h => Or.inr h
  · simp only [walkDrawing_E, GraphWalk.edges_append, List.mem_append]
    exact fun _ h => Or.inr h

private theorem walkDrawing_of_path {H P : Drawing S} (hP : P.IsSubdrawing H)
    {a b : S} (h : P.IsPathBetween a b) :
    ∃ W : GraphWalk H.toGraph a b, W.IsSimple ∧ P = walkDrawing H W := by
  obtain ⟨W, hW, hV, hE⟩ := h
  obtain ⟨A, hAs, hAe⟩ := hP.exists_walk_up W
  have hA : A.IsSimple := by
    change A.support.Nodup
    rw [hAs]
    exact hW
  refine ⟨A, hA, Drawing.ext_of_V_E ?_ ?_⟩
  · rw [walkDrawing_V, hAs, hV]
  · rw [walkDrawing_E, hAe, hE]

/-- Drawn paths that meet another subdrawing at only their initial vertex
share only that point with it. -/
theorem path_meets_at_start {H P C : Drawing S} (hP : P.IsSubdrawing H) (hC : C.IsSubdrawing H)
    {a b : S} (hp : P.IsPathBetween a b) (hm : P.V ∩ C.V = {a}) : P.U ∩ C.U = {a} := by
  obtain ⟨W, hW, rfl⟩ := walkDrawing_of_path hP hp
  have he : Disjoint (walkDrawing H W).E C.E := by
    refine Set.disjoint_left.2 ?_
    intro f hf hc
    obtain ⟨x, y, hxy⟩ := C.toGraph.edge_mem_iff_exists_isLink f |>.1 hc
    have hxy' := (hC.isLink_iff hc).1 hxy
    have hw : f ∈ W.edges := by rwa [walkDrawing_E] at hf
    have hx : x ∈ (walkDrawing H W).V ∩ C.V :=
      ⟨(walkDrawing_V H W).symm ▸ W.left_mem_support_of_mem_edges hw hxy', hxy.2.1⟩
    have hy : y ∈ (walkDrawing H W).V ∩ C.V :=
      ⟨(walkDrawing_V H W).symm ▸ W.left_mem_support_of_mem_edges hw hxy'.symm, hxy.2.2.1⟩
    rw [hm] at hx hy
    exact not_isLink_self_of_mem_edges_of_isSimple W hW hw (mem_singleton_iff.1 hx ▸ mem_singleton_iff.1 hy ▸ hxy')
  rw [GraphMinor.GM14.U_inter_of_disjoint (walkDrawing_isSubdrawing H W) hC he, hm]

/-- Split a crossing path at its first boundary vertex, keeping both
subdrawings and their exact union. The initial segment lies in the disc. -/
theorem split_at_first_drawn_disc_contact {X : Type} [TopologicalSpace X] [T2Space X]
    {H P C : Drawing X} (hP : P.IsSubdrawing H) (hC : C.IsSubdrawing H)
    {A : Set X} (hA : IsClosed A) (hbd : frontier A = C.U)
    {a b : X} (hp : P.IsPathBetween a b) (ha : a ∈ interior A) (hb : b ∉ A) :
    ∃ z ∈ C.V, ∃ Q T : Drawing X, Q.IsSubdrawing P ∧ Q.IsPathBetween a z ∧
      Q.U ⊆ A ∧ Q.U ∩ C.U = {z} ∧ T.IsSubdrawing P ∧ T.IsPathBetween z b ∧
      P.U = Q.U ∪ T.U := by
  obtain ⟨W, hW, hWD⟩ := walkDrawing_of_path hP hp
  have hit : ∃ z, z ∈ W.support ∧ z ∈ C.V := by
    by_contra! hn
    have hV : Disjoint P.V C.V := Set.disjoint_left.2 fun z hz => hn z (by
      rwa [hWD, walkDrawing_V] at hz)
    have hE := disjoint_E_of_disjoint_V hP hC hV
    have hedge : Disjoint P.U (frontier A) := by
      rw [hbd, Set.disjoint_iff_inter_eq_empty, GM14.U_inter_of_disjoint hP hC hE]
      exact Set.disjoint_iff_inter_eq_empty.1 hV
    rcases GM14.subset_or_disjoint_of_frontier hA (IsDrawingPath.isPreconnected_U ⟨a, b, hp⟩) hedge with h | h
    · exact hb (h (P.V_subset_U (path_start_mem (Drawing.IsPathBetween.symm hp))))
    · exact Set.disjoint_left.1 h (P.V_subset_U (path_start_mem hp)) (interior_subset ha)
  obtain ⟨z, hz, L, R, hsplit, hfirst⟩ := exists_first_hit_split W hit
  have hL := (isSimple_of_append (hsplit ▸ hW)).1
  let Q := walkDrawing H L
  have hPQ : P = walkDrawing H (L.append R) := hWD.trans (congrArg (walkDrawing H) hsplit)
  have hQP : Q.IsSubdrawing P := hPQ.symm ▸ (subdrawing_append L R).1
  have hPath := walkDrawing_isPathBetween H hL
  have hContactV : Q.V ∩ C.V = {z} := by
    change (walkDrawing H L).V ∩ C.V = {z}
    rw [walkDrawing_V]
    exact Set.ext fun w => ⟨fun hw => hfirst w hw.1 hw.2, fun h => by
      obtain rfl : w = z := h
      exact ⟨L.end_mem_support, hz⟩⟩
  have hContact := path_meets_at_start (hQP.trans hP) hC (Drawing.IsPathBetween.symm hPath) hContactV
  have hzA : z ∈ frontier A := hbd.symm ▸ C.V_subset_U hz
  have hne : a ≠ z := fun h => hzA.2 (h ▸ ha)
  have hoff : Disjoint (Q.U \ {z}) (frontier A) := by
    rw [hbd]
    exact Set.disjoint_left.2 fun w hw hc => hw.2 (hContact ▸ (show w ∈ Q.U ∩ C.U from ⟨hw.1, hc⟩))
  have hsmall : Q.U \ {z} ⊆ A := by
    rcases GM14.subset_or_disjoint_of_frontier hA
      (GM14.isLine_of_isPathBetween hPath hne).isPreconnected_diff_right hoff with h | h
    · exact h
    · exact False.elim (Set.disjoint_left.1 h ⟨Q.V_subset_U (path_start_mem hPath), hne⟩ (interior_subset ha))
  let T := walkDrawing H R
  refine ⟨z, hz, Q, T, hQP, hPath, fun w hw => ?_, hContact, hPQ.symm ▸ (subdrawing_append L R).2,
    walkDrawing_isPathBetween H (isSimple_of_append (hsplit ▸ hW)).2, ?_⟩
  · by_cases h : w = z
    · exact h.symm ▸ hA.frontier_subset hzA
    · exact hsmall ⟨hw, h⟩
  · rw [hPQ, walkDrawing_append_U]

/-- A path from the interior to the exterior of a drawn boundary has a
prefix that ends on its first boundary vertex and lies on the closed side
containing its starting point. -/
theorem first_drawn_disc_contact {X : Type} [TopologicalSpace X] [T2Space X]
    {H P C : Drawing X} (hP : P.IsSubdrawing H) (hC : C.IsSubdrawing H)
    {A : Set X} (hA : IsClosed A) (hbd : frontier A = C.U)
    {a b : X} (hp : P.IsPathBetween a b) (ha : a ∈ interior A) (hb : b ∉ A) :
    ∃ z ∈ C.V, ∃ Q : Drawing X, Q.IsSubdrawing P ∧ Q.IsPathBetween a z ∧
      Q.U ⊆ A ∧ Q.U ∩ C.U = {z} := by
  obtain ⟨z, hz, Q, _, sub, path, inside, touch, _, _, _⟩ :=
    split_at_first_drawn_disc_contact hP hC hA hbd hp ha hb
  exact ⟨z, hz, Q, sub, path, inside, touch⟩

/-- Trim a path at its last visit to the initial boundary. If the original
intersection was a path, the part removed lies on the boundary itself. -/
theorem trim_annulus_initial_boundary {H P C : Drawing S} (hP : P.IsSubdrawing H) (hC : C.IsSubdrawing H)
    {a b : S} (hp : P.IsPathBetween a b) (ha : a ∈ C.V)
    (hpc : IsDrawingPath (Drawing.inf H P C)) :
    ∃ v ∈ C.V, ∃ Q : Drawing S, Q.IsSubdrawing P ∧ Q.IsPathBetween v b ∧
      Q.V ∩ C.V = {v} ∧ P.U ⊆ C.U ∪ Q.U := by
  obtain ⟨W, hW, hWdraw⟩ := walkDrawing_of_path hP (Drawing.IsPathBetween.symm hp)
  obtain ⟨v, hv, L, R, hsplit, hlast⟩ := exists_first_hit_split W ⟨a, W.end_mem_support, ha⟩
  have hsimple := isSimple_of_append (hsplit ▸ hW)
  let Q := walkDrawing H L
  let A := walkDrawing H R
  have hPQ : P = walkDrawing H (L.append R) := hWdraw.trans (congrArg (walkDrawing H) hsplit)
  have hUnion : P.U = Q.U ∪ A.U := hPQ ▸ walkDrawing_append_U H L R
  have hsubQ : Q.IsSubdrawing P := hPQ.symm ▸ (subdrawing_append L R).1
  have hsubA : A.IsSubdrawing P := hPQ.symm ▸ (subdrawing_append L R).2
  have hpQ : Q.IsPathBetween b v := walkDrawing_isPathBetween H hsimple.1
  have hpA : A.IsPathBetween v a := walkDrawing_isPathBetween H hsimple.2
  have htQ : Q.V ∩ C.V = {v} := by
    change (walkDrawing H L).V ∩ C.V = {v}
    rw [walkDrawing_V]
    ext x
    exact ⟨fun hx => hlast x hx.1 hx.2, fun hx => by
      have he : x = v := hx
      exact he.symm ▸ ⟨L.end_mem_support, hv⟩⟩
  have hQU : Q.U ∩ C.U = {v} := path_meets_at_start (hsubQ.trans hP) hC (Drawing.IsPathBetween.symm hpQ) htQ
  have hvA : v ∈ A.U := A.V_subset_U (path_start_mem hpA)
  have haA : a ∈ A.U := A.V_subset_U (path_start_mem (Drawing.IsPathBetween.symm hpA))
  have hArc : P.U ∩ C.U = A.U ∩ C.U := by
    rw [hUnion, union_inter_distrib_right, hQU]
    exact union_eq_right.2 (fun z hz => (show z = v from hz).symm ▸ ⟨hvA, C.V_subset_U hv⟩)
  have hpre : IsPreconnected (A.U ∩ C.U) := by
    rw [← hArc, ← Drawing.inf_U hP hC]
    exact hpc.isPreconnected_U
  have hAC : A.U ⊆ C.U := by
    by_cases he : v = a
    · have hRnil : R.support = [a] := by
        subst v
        cases R with
        | nil => rfl
        | cons e K =>
          exact ((List.nodup_cons.1 hsimple.2).1 K.end_mem_support).elim
      intro z hz
      rcases (mem_walkDrawing_U H R).1 hz with h | ⟨f, hf, _⟩
      · rw [hRnil, List.mem_singleton] at h
        exact h.symm ▸ C.V_subset_U ha
      · have hfE : f ∈ (walkDrawing H R).E := by rwa [walkDrawing_E]
        obtain ⟨y, hy, hey⟩ := (H.toGraph.edge_mem_iff_exists_isLink f).1
          ((walkDrawing_isSubdrawing H R).2 hfE)
        have hy' := R.left_mem_support_of_mem_edges hf hey
        have hey' := R.left_mem_support_of_mem_edges hf hey.symm
        rw [hRnil, List.mem_singleton] at hy' hey'
        exact (not_isLink_self_of_mem_edges_of_isSimple R hsimple.2 hf (hey'.symm ▸ hy' ▸ hey)).elim
    · have hLine : IsLineWithEnds A.U v a := GraphMinor.GM14.isLine_of_isPathBetween hpA he
      have heq := hLine.eq_of_subset hpre inter_subset_left ⟨hvA, C.V_subset_U hv⟩ ⟨haA, C.V_subset_U ha⟩
      rw [← heq]
      exact inter_subset_right
  refine ⟨v, hv, Q, hsubQ, Drawing.IsPathBetween.symm hpQ, htQ, ?_⟩
  rw [hUnion]
  exact union_subset (fun _ hz => Or.inr hz) (fun _ hz => Or.inl (hAC hz))

/-- Join two drawn paths whose only common vertex is the joint. -/
theorem append_drawn_paths {H P Q : Drawing S} (hP : P.IsSubdrawing H) (hQ : Q.IsSubdrawing H)
    {a v b : S} (hp : P.IsPathBetween a v) (hq : Q.IsPathBetween v b)
    (hdis : P.V ∩ Q.V ⊆ {v}) :
    (H.sup P Q).IsPathBetween a b ∧ (H.sup P Q).U = P.U ∪ Q.U := by
  obtain ⟨L, hL, hLP⟩ := walkDrawing_of_path hP hp
  obtain ⟨R, hR, hRQ⟩ := walkDrawing_of_path hQ hq
  have happ := GraphMinor.GM11.isSimple_append' hL hR (fun x hx hy =>
    hdis ⟨hLP.symm ▸ (walkDrawing_V H L).symm ▸ hx, hRQ.symm ▸ (walkDrawing_V H R).symm ▸ hy⟩)
  have hdraw : H.sup P Q = walkDrawing H (L.append R) := by
    apply Drawing.ext_of_V_E
    · rw [Drawing.sup_V hP hQ, hLP, hRQ, walkDrawing_V, walkDrawing_V, walkDrawing_V]
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, GraphWalk.mem_support_append]
    · rw [Drawing.sup_E hP hQ, hLP, hRQ, walkDrawing_E, walkDrawing_E, walkDrawing_E]
      ext e
      exact (by
        rw [mem_ofPred_eq, GraphWalk.edges_append, List.mem_append]
        rfl)
  exact ⟨hdraw.symm ▸ walkDrawing_isPathBetween H happ,
    hdraw.symm ▸ hLP.symm ▸ hRQ.symm ▸ walkDrawing_append_U H L R⟩

end Paper2.HighTangle
