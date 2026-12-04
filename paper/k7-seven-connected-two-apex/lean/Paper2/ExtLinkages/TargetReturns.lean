module

public import Paper2.ExtLinkages.TargetTemplate
public import Paper2.ExtLinkages.SpecialPockets
import Paper2.ExtLinkages.TemplatePaths
public import GraphMinor.GM22.Section3

/-! Return paths supported on a subdivided target, and the shortcut
obstruction for an edge-minimal realisation. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Graph Set GraphMinor.GM09 GraphMinor.GM22

/-- The union of the paths realising the template edges. -/
def SubdivisionPaths.supportGraph {V E : Type} {G : Graph V E} {n r : ℕ}
    {c : Fin n → V} {a b : Fin r → Fin n} (P : SubdivisionPaths G c a b) : Graph V E :=
  subgraphUnionFamily G ⊥ P.path

theorem SubdivisionPaths.path_le_supportGraph {V E : Type} {G : Graph V E} {n r : ℕ}
    {c : Fin n → V} {a b : Fin r → Fin n} (P : SubdivisionPaths G c a b) (i : Fin r) :
    P.path i ≤ P.supportGraph := le_subgraphUnionFamily_right bot_le (fun j => (P.ends j).le) i

theorem SubdivisionPaths.supportGraph_le {V E : Type} {G : Graph V E} {n r : ℕ}
    {c : Fin n → V} {a b : Fin r → Fin n} (P : SubdivisionPaths G c a b) : P.supportGraph ≤ G :=
  subgraphUnionFamily_le bot_le (fun j => (P.ends j).le)

theorem SubdivisionPaths.edgeSet_supportGraph {V E : Type} {G : Graph V E} {n r : ℕ}
    {c : Fin n → V} {a b : Fin r → Fin n} (P : SubdivisionPaths G c a b) :
    E(P.supportGraph) = ⋃ i, E(P.path i) := by
  rw [supportGraph, edgeSet_subgraphUnionFamily bot_le (fun j => (P.ends j).le)]
  simp

/-- An ordinary return lies on one piece. A special return joins the
prefixes of two pieces meeting at the same junction. -/
inductive ReturnOnTarget {V E : Type} {S : Society V E} {N : Neighborhood V E}
    {D : Presentation N} {n r : ℕ} {J : TargetTemplate n r} {c : Fin n → V}
    (P : SubdivisionPaths S.G c J.a J.b) (R : InnerReturn D) : Prop
  | ordinary (i : Fin r) (sub : R.graph ≤ P.path i)
  | special (w : Fin n) (i j : Fin r) (A B : Graph V E)
      (junction : w ∉ J.leaves) (distinct : i ≠ j)
      (subA : A ≤ P.path i) (subB : B ≤ P.path j)
      (left : IsGraphPathWithEnds N.G A (c w) R.a)
      (right : IsGraphPathWithEnds N.G B (c w) R.b)
      (armsMeet : V(A) ∩ V(B) = {c w})
      (union_eq : subgraphUnion N.G A B = R.graph)
      (centre : (V(R.graph) \ N.Ω₀.bar) ∩ range c = {c w})

/-- A return with a single junction in its interior consists of two
pieces ending at that junction. -/
theorem ReturnOnTarget.of_single_junction {V E : Type} {S T : Society V E} {N : Neighborhood V E}
    (hcomp : S.IsComposition T N) {D : Presentation N} {n r : ℕ} {J : TargetTemplate n r}
    {fixed c : Fin n → V} {P : SubdivisionPaths S.G c J.a J.b} (hc : J.Placement fixed c)
    {R : InnerReturn D} (hR : R.graph ≤ P.supportGraph) {w : Fin n} (hw : w ∉ J.leaves)
    (hcentre : (V(R.graph) \ N.Ω₀.bar) ∩ range c = {c w}) : ReturnOnTarget P R := by
  have hNG := hcomp.1.1.2.1
  have hmem : c w ∈ V(R.graph) \ N.Ω₀.bar :=
    (show c w ∈ (V(R.graph) \ N.Ω₀.bar) ∩ range c from hcentre.symm ▸ mem_singleton _).1
  have hnxa : c w ≠ R.a := fun h => hmem.2 (h.symm ▸ R.a_mem)
  have hnxb : c w ≠ R.b := fun h => hmem.2 (h.symm ▸ R.b_mem)
  obtain ⟨A, B, hAR, hBR, hAp, hBp, heq, hAB, hEAB⟩ := R.path.exists_split_at hmem.1
  have hAp' := hAp.symm.mono R.path.le
  have hBp' := hBp.mono R.path.le
  have onePiece {A B : Graph V E} {x y : V}
      (hAR : A ≤ R.graph) (hBR : B ≤ R.graph) (hAp : IsGraphPathWithEnds N.G A (c w) x)
      (hAB : V(A) ∩ V(B) = {c w}) (hyB : y ∈ V(B)) (hy : y ≠ c w)
      (hends : ({R.a, R.b} : Set V) = {x, y}) (hne : c w ≠ x) : ∃ i, A ≤ P.path i := by
    have hcov : E(A) ⊆ ⋃ i, E(P.path i) :=
      (hAR.trans hR).edgeSet_mono.trans P.edgeSet_supportGraph.subset
    refine path_le_member_of_edges_covered (fun i => (P.ends i).le) P.meet
      (hAp.mono hNG) hne hcov (disjoint_left.mpr ?_)
    rintro v ⟨hvA, hnv⟩ hvc
    have hvR := hAR.vertexSet_mono hvA
    by_cases hv₀ : v ∈ N.Ω₀.bar
    · have hvxy : v ∈ ({x, y} : Set V) := hends ▸ (show v ∈ ({R.a, R.b} : Set V) from
        by_contra fun h => disjoint_left.mp R.disjoint_inner ⟨hvR, h⟩ hv₀)
      rcases hvxy with rfl | rfl
      · exact hnv (Or.inr rfl)
      · exact hy (mem_singleton_iff.mp (hAB ▸ ⟨hvA, hyB⟩))
    · exact hnv (Or.inl (mem_singleton_iff.mp (hcentre ▸ ⟨⟨hvR, hv₀⟩, hvc⟩)))
  obtain ⟨i, hi⟩ := onePiece hAR hBR hAp' hAB hBp.right_mem hnxb.symm rfl hnxa
  obtain ⟨j, hj⟩ := onePiece hBR hAR hBp' (inter_comm _ _ ▸ hAB) hAp.left_mem hnxa.symm
    (pair_comm _ _) hnxb
  have hij : i ≠ j := by
    rintro rfl
    obtain ⟨e, he, hew⟩ := hAp.symm.exists_inc_left_of_ne hnxa
    obtain ⟨f, hf, hfw⟩ := hBp.exists_inc_left_of_ne hnxb
    have hE : e ≠ f := fun h => disjoint_left.mp hEAB he (h.symm ▸ hf)
    have hwi := (J.junction_mem_path_iff hc P hw i).mp (hj.vertexSet_mono hBp.left_mem)
    have hsame {z : V} (h : IsGraphPathWithEnds S.G (P.path i) (c w) z) : e = f :=
      h.inc_left_unique (hi.edgeSet_mono he) (hj.edgeSet_mono hf) (hew.mono hi) (hfw.mono hj)
    rcases hwi with he | he
    · exact hE (hsame (he ▸ P.ends i))
    · exact hE (hsame (he ▸ (P.ends i).symm))
  have hU : subgraphUnion N.G A B = R.graph := by
    refine (Compatible.of_le_le (subgraphUnion_le hAp'.le hBp'.le) R.path.le).ext ?_ ?_
    · rw [vertexSet_subgraphUnion, ← heq, vertexSet_subgraphUnion]
    · rw [edgeSet_subgraphUnion hAp'.le hBp'.le, ← heq, edgeSet_subgraphUnion hAR hBR]
  exact .special w i j A B hw hij hi hj hAp' hBp' hAB hU hcentre

theorem ReturnOnTarget.le_supportGraph {V E : Type} {S T : Society V E} {N : Neighborhood V E}
    (hcomp : S.IsComposition T N) {D : Presentation N} {n r : ℕ}
    {J : TargetTemplate n r} {c : Fin n → V} {P : SubdivisionPaths S.G c J.a J.b} {R : InnerReturn D}
    (hR : ReturnOnTarget P R) : R.graph ≤ P.supportGraph := by
  cases hR with
  | ordinary i hi => exact hi.trans (P.path_le_supportGraph i)
  | special w i j A B hw hij hA hB hAp hBp hAB hU hcentre =>
    have ha := hA.trans (P.path_le_supportGraph i)
    have hb := hB.trans (P.path_le_supportGraph j)
    rw [← hU]
    refine (Compatible.of_le_le ((subgraphUnion_le hAp.le hBp.le).trans hcomp.1.1.2.1)
      P.supportGraph_le).le_iff.mpr ⟨?_, ?_⟩
    · rw [vertexSet_subgraphUnion]
      exact union_subset ha.vertexSet_mono hb.vertexSet_mono
    · rw [edgeSet_subgraphUnion hAp.le hBp.le]
      exact union_subset ha.edgeSet_mono hb.edgeSet_mono

/-- A shortcut blocker cannot leave a return at an internal vertex of
one target piece. A different piece can meet that piece only at a centre. -/
theorem ReturnOnTarget.incident_saturation {V E : Type} {S T : Society V E} {N : Neighborhood V E}
    (hcomp : S.IsComposition T N) {D : Presentation N} {n r : ℕ}
    {J : TargetTemplate n r} {c : Fin n → V} {P : SubdivisionPaths S.G c J.a J.b} {R : InnerReturn D}
    (hR : ReturnOnTarget P R) (i : Fin r) {e : E} {v u : V} (he : (P.path i).IsLink e v u)
    (hv : v ∈ V(R.graph)) (hv₀ : v ∉ N.Ω₀.bar) (hvc : v ∉ range c) : e ∈ E(R.graph) := by
  have saturated {j : Fin r} {A : Graph V E} {x y : V} (hA : A ≤ P.path j)
      (hAp : IsGraphPathWithEnds N.G A x y) (hAv : v ∈ V(A) \ {x, y}) : e ∈ E(A) := by
    have hji : j = i := by
      by_contra h
      exact hvc (P.meet h ⟨hA.vertexSet_mono hAv.1, he.left_mem⟩)
    subst j
    exact incident_edges_of_subpath_at_interior_vertex (P.ends i) (hAp.mono hcomp.1.1.2.1)
      hA hAv ⟨u, he⟩
  cases hR with
  | ordinary j hj =>
    exact saturated hj R.path ⟨hv, fun h => hv₀ (h.elim (fun h => h.symm ▸ R.a_mem)
      (fun h => h.symm ▸ R.b_mem))⟩
  | special w j k A B hw hjk hA hB hAp hBp hAB hU hcentre =>
    have hv' : v ∈ V(A) ∪ V(B) := by rwa [← vertexSet_subgraphUnion N.G, hU]
    rw [← hU, edgeSet_subgraphUnion hAp.le hBp.le]
    rcases hv' with hvA | hvB
    · exact Or.inl (saturated hA hAp ⟨hvA, fun h => h.elim (fun h => hvc ⟨w, h.symm⟩)
        (fun h => hv₀ (h.symm ▸ R.a_mem))⟩)
    · exact Or.inr (saturated hB hBp ⟨hvB, fun h => h.elim (fun h => hvc ⟨w, h.symm⟩)
        (fun h => hv₀ (h.symm ▸ R.b_mem))⟩)

/-- Every shortcut of a return on an edge-minimal target is blocked.
For a special return the replaced segment either lies on one arm or
is the union of two prefixes at the junction. In the latter case reroute
the prefix containing an off-ring edge. -/
theorem ReturnOnTarget.ring_shortcut_blocked {V E : Type} {S T : Society V E} {N : Neighborhood V E}
    (hcomp : S.IsComposition T N) {D : Presentation N} {n r : ℕ}
    {J : TargetTemplate n r} {fixed c : Fin n → V} {P : SubdivisionPaths S.G c J.a J.b} {R : InnerReturn D}
    (hc : J.Placement fixed c) (hR : ReturnOnTarget P R) (rings : Set E)
    (hminOrd : ∀ P' : SubdivisionPaths S.G c J.a J.b,
      (P.offRingEdges rings).ncard ≤ (P'.offRingEdges rings).ncard)
    (hminSpecial : ∀ {w : Fin n}, w ∉ J.leaves → c w ∈ V(R.graph) \ N.Ω₀.bar →
      ∀ {z : V}, z ∉ range c → ∀ P' : SubdivisionPaths S.G (Function.update c w z) J.a J.b,
        (P.offRingEdges rings).ncard ≤ (P'.offRingEdges rings).ncard)
    {x y : V} {Q U : Graph V E} (hQ : IsGraphPathWithEnds N.G Q x y)
    (hU : IsGraphPathWithEnds N.G U x y) (hUR : U ≤ R.graph) (hQr : E(Q) ⊆ rings)
    (hQ₀ : Disjoint V(Q) N.Ω₀.bar) (hQc : V(Q) ∩ range c ⊆ {x, y})
    (hE : (E(U) \ rings).Nonempty) : ∃ z ∈ V(Q) \ {x, y}, z ∈ ⋃ j, V(P.path j) := by
  have hNG := hcomp.1.1.2.1
  let Blocked := ∃ z ∈ V(Q) \ {x, y}, z ∈ ⋃ j, V(P.path j)
  have onOne {i : Fin r} (hle : U ≤ P.path i) : Blocked :=
    P.ring_shortcut_on_edge_blocked rings S.finite_E hminOrd (J.path_edges_disjoint hc P)
      i (hU.mono hNG) hle (hQ.mono hNG) hQr hQc hE
  have hxR := hUR.vertexSet_mono hU.left_mem
  have hyR := hUR.vertexSet_mono hU.right_mem
  cases hR with
  | ordinary i hi => exact onOne (hUR.trans hi)
  | special w i j A B hw hij hA hB hAp hBp hAB hUeq hcentre =>
    have hwR : c w ∈ V(R.graph) \ N.Ω₀.bar :=
      (show c w ∈ (V(R.graph) \ N.Ω₀.bar) ∩ range c from hcentre.symm ▸ mem_singleton _).1
    have hAR := hUeq ▸ le_subgraphUnion_left hAp.le hBp.le
    have hBR := hUeq ▸ le_subgraphUnion_right hAp.le hBp.le
    have hix := (J.junction_mem_path_iff hc P hw i).mp (hA.vertexSet_mono hAp.left_mem)
    have hjx := (J.junction_mem_path_iff hc P hw j).mp (hB.vertexSet_mono hBp.left_mem)
    have same_arm {k : Fin r} {C : Graph V E} {p : V}
        (hC : C ≤ P.path k) (hCR : C ≤ R.graph) (hCp : IsGraphPathWithEnds N.G C (c w) p)
        (hx : x ∈ V(C)) (hy : y ∈ V(C)) : Blocked := by
      obtain ⟨L, hLC, _, hL⟩ := hCp.exists_subpath hx hy
      have he := eq_of_isGraphPathWithEnds_le R.path hL (hLC.trans hCR) hU hUR
      exact onOne (he ▸ hLC.trans hC)
    have cross_arm {i j : Fin r} {A B : Graph V E} {p q x y : V}
        (hij : i ≠ j) (hi : J.a i = w ∨ J.b i = w) (hj : J.a j = w ∨ J.b j = w)
        (hAle : A ≤ P.path i) (hBle : B ≤ P.path j) (hAR : A ≤ R.graph) (hBR : B ≤ R.graph)
        (hAp : IsGraphPathWithEnds N.G A (c w) p) (hBp : IsGraphPathWithEnds N.G B (c w) q)
        (hAB : V(A) ∩ V(B) = {c w}) (hx : x ∈ V(A)) (hy : y ∈ V(B))
        (hxc : x ≠ c w) (hyc : y ≠ c w) (hQ : IsGraphPathWithEnds N.G Q x y)
        (hU : IsGraphPathWithEnds N.G U x y) (hQc : V(Q) ∩ range c ⊆ {x, y}) :
        ∃ z ∈ V(Q) \ {x, y}, z ∈ ⋃ j, V(P.path j) := by
      obtain ⟨L, hLA, _, hL⟩ := hAp.exists_subpath hAp.left_mem hx
      obtain ⟨M, hMB, _, hM⟩ := hBp.exists_subpath hBp.left_mem hy
      have hLM : V(L) ∩ V(M) = {c w} := subset_antisymm
        ((inter_subset_inter hLA.vertexSet_mono hMB.vertexSet_mono).trans hAB.subset)
        (singleton_subset_iff.mpr ⟨hL.left_mem, hM.left_mem⟩)
      have hp := hL.symm.subgraphUnion hM hLM
      have hle := (subgraphUnion_le_iff hL.le hM.le R.path.le).mpr ⟨hLA.trans hAR, hMB.trans hBR⟩
      have he := eq_of_isGraphPathWithEnds_le R.path hp hle hU hUR
      have hfresh {z : V} (hz : z ∈ V(R.graph)) (h₀ : z ∉ N.Ω₀.bar) (hn : z ≠ c w) : z ∉ range c :=
        fun h => hn (mem_singleton_iff.mp (hcentre ▸ ⟨⟨hz, h₀⟩, h⟩))
      have hxno := hfresh (hAR.vertexSet_mono hx) (fun h => disjoint_left.mp hQ₀ hQ.left_mem h) hxc
      have hyno := hfresh (hBR.vertexSet_mono hy) (fun h => disjoint_left.mp hQ₀ hQ.right_mem h) hyc
      have hdis : Disjoint V(Q) (range c) := disjoint_left.mpr fun v hv hvc =>
        (hQc ⟨hv, hvc⟩).elim (fun h => hxno (h ▸ hvc)) (fun h => hyno (h ▸ hvc))
      obtain ⟨f, hf, hfR⟩ := hE
      have hf' : f ∈ E(L) ∪ E(M) := by rwa [← he, edgeSet_subgraphUnion hL.le hM.le] at hf
      rcases hf' with hf' | hf'
      · exact J.ring_shortcut_across_junction_blocked hc P rings S.finite_E hw hij hi hj
          (hminSpecial hw hwR hyno) (hL.of_le (hLA.trans hAle)) (hBle.vertexSet_mono hy)
          (hQ.mono hNG) hQr hdis ⟨f, hf', hfR⟩
      · simpa only [pair_comm] using J.ring_shortcut_across_junction_blocked hc P rings S.finite_E hw
          hij.symm hj hi (hminSpecial hw hwR hxno) (hM.of_le (hMB.trans hBle)) (hAle.vertexSet_mono hx)
          (hQ.symm.mono hNG) hQr hdis ⟨f, hf', hfR⟩
    have hxAB : x ∈ V(A) ∪ V(B) := by rwa [← vertexSet_subgraphUnion N.G, hUeq]
    have hyAB : y ∈ V(A) ∪ V(B) := by rwa [← vertexSet_subgraphUnion N.G, hUeq]
    by_cases hxA : x ∈ V(A) <;> by_cases hyA : y ∈ V(A)
    · exact same_arm hA hAR hAp hxA hyA
    · have hyB := hyAB.resolve_left hyA
      by_cases hxB : x ∈ V(B)
      · exact same_arm hB hBR hBp hxB hyB
      exact cross_arm hij hix hjx hA hB hAR hBR hAp hBp hAB hxA hyB
        (fun h => hxB (h.symm ▸ hBp.left_mem)) (fun h => hyA (h.symm ▸ hAp.left_mem)) hQ hU hQc
    · have hxB := hxAB.resolve_left hxA
      by_cases hyB : y ∈ V(B)
      · exact same_arm hB hBR hBp hxB hyB
      simpa only [pair_comm] using cross_arm hij hix hjx hA hB hAR hBR hAp hBp hAB hyA hxB
        (fun h => hyB (h.symm ▸ hBp.left_mem)) (fun h => hxA (h.symm ▸ hAp.left_mem))
        hQ.symm hU.symm (pair_comm x y ▸ hQc)
    · exact same_arm hB hBR hBp (hxAB.resolve_left hxA) (hyAB.resolve_left hyA)

end Paper2.ExtLinkages
