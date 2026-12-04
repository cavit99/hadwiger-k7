module

public import Paper2.ExtTW2022.LinkageConsensus
public import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM06.Section3Basic
import GraphMinor.GM07.CuffSegments
import GraphMinor.GM09.Section3a
import GraphMinor.GM12.Section4BranchUnions
import GraphMinor.GM21.Final
import GraphMinor.GM21.LinkagePaths

public section

namespace Paper2.ExtTW2022

open Graph Set GraphMinor GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM21
open GraphMinor.Surface

/-- The labelled graph underlying a disjoint family of prescribed paths. -/
@[expose] def graphFamilyUnion {V E I : Type} (G : Graph V E) (P : I → Graph V E) : Graph V E :=
  subgraphSUnion G (range P)

private theorem familyUnion_edges {V E I : Type} {G : Graph V E} {P : I → Graph V E}
    (hP : ∀ i, P i ≤ G) : E(graphFamilyUnion G P) = ⋃ i, E(P i) := by
  have hsub : ∀ Q ∈ range P, Q ≤ G := by rintro _ ⟨i, rfl⟩; exact hP i
  rw [graphFamilyUnion, edgeSet_subgraphSUnion hsub]
  ext e
  exact ⟨fun h => by obtain ⟨_, ⟨i, rfl⟩, he⟩ := mem_iUnion₂.mp h; exact mem_iUnion.mpr ⟨i, he⟩,
    fun h => by obtain ⟨i, he⟩ := mem_iUnion.mp h; exact mem_iUnion₂.mpr ⟨P i, mem_range_self i, he⟩⟩

private theorem familyUnion_mem_vertices {V E I : Type} {G : Graph V E} {P : I → Graph V E}
    {x : V} : x ∈ V(graphFamilyUnion G P) ↔ ∃ i, x ∈ V(P i) := by
  rw [graphFamilyUnion, vertexSet_subgraphSUnion]
  exact ⟨fun h => by obtain ⟨_, ⟨i, rfl⟩, hx⟩ := mem_iUnion₂.mp h; exact ⟨i, hx⟩,
    fun ⟨i, hx⟩ => mem_iUnion₂.mpr ⟨P i, mem_range_self i, hx⟩⟩

/-- A union of pairwise vertex-disjoint connected subgraphs has exactly
those subgraphs as its components. -/
theorem graphComponents_graphFamilyUnion {V E I : Type} {G : Graph V E} {P : I → Graph V E}
    (hP : ∀ i, P i ≤ G) (hConn : ∀ i, IsGraphConnected (P i))
    (hDis : Pairwise fun i j => Disjoint V(P i) V(P j)) :
    graphComponents (graphFamilyUnion G P) = range P := by
  let L := graphFamilyUnion G P
  have hSub : ∀ Q ∈ range P, Q ≤ G := by rintro _ ⟨i, rfl⟩; exact hP i
  have hLG : L ≤ G := subgraphSUnion_le hSub
  have hComp (i : I) : IsGraphComponent (P i) L := by
    have hiL : P i ≤ L := le_subgraphSUnion hSub (mem_range_self i)
    refine ⟨hiL, hConn i, fun K hiK hKL hK => ?_⟩
    have hLink {e : E} {x y : V} (h : L.IsLink e x y) (hx : x ∈ V(P i)) :
        (P i).IsLink e x y := by
      obtain ⟨j, he⟩ := mem_iUnion.mp (familyUnion_edges hP ▸ h.edge_mem)
      have hl := ((hP j).isLink_iff he).mpr (h.mono hLG)
      have hij : i = j := Classical.byContradiction fun hne => disjoint_left.mp (hDis hne) hx hl.left_mem
      exact hij.symm ▸ hl
    have hStay {x y : V} (W : GraphWalk L x y) (hx : x ∈ V(P i)) : y ∈ V(P i) := by
      induction W with
      | nil => exact hx
      | cons h W ih => exact ih (hLink h hx).right_mem
    obtain ⟨x, hx⟩ := (hConn i).1
    have hV : V(K) ⊆ V(P i) := by
      intro y hy
      obtain ⟨W⟩ := hK.2 x (hiK.vertexSet_mono hx) y hy
      exact hStay (W.mono hKL) hx
    apply le_antisymm _ hiK
    exact ⟨hV, fun _ _ _ h => hLink (h.mono hKL) (hV h.left_mem)⟩
  ext Q
  exact ⟨fun h => by
    obtain ⟨x, hx⟩ := h.2.1.1
    obtain ⟨i, hi⟩ := familyUnion_mem_vertices.mp (h.1.vertexSet_mono hx)
    exact ⟨i, (h.eq_of_mem_mem (hComp i) hx hi).symm⟩,
    fun ⟨i, hi⟩ => hi ▸ hComp i⟩

/-- A finite labelled graph regarded as a hypergraph, with its original
vertices and edge labels. -/
@[expose] def finiteGraphHypergraph {V E : Type} [Finite V] [Finite E] (G : Graph V E) : Hypergraph V E :=
  Hypergraph.ofGraph G (toFinite _) (toFinite _)

private theorem graphPath_terminals {V E : Type} [Finite V] [Finite E]
    {G P : Graph V E} {a b : V} (h : IsGraphPathWithEnds G P a b) :
    terminals (finiteGraphHypergraph P) = {a, b} := by
  let P' := finiteGraphHypergraph P
  have hPath : IsPathGraph P' :=
    (Final.isGraphPath_iff_isPathGraph h.le (toFinite _) (toFinite _)).mp ⟨a, b, h⟩
  have hDegree (x : V) : vertexDegree P' x = (incidentEdges P' x).ncard :=
    vertexDegree_eq_ncard_incidentEdges hPath.2.2.2.1 x
  have hEnd {u v : V} (hp : IsGraphPathWithEnds G P u v) : (incidentEdges P' u).ncard ≤ 1 := by
    apply (ncard_le_one (toFinite _)).mpr
    intro e he f hf
    obtain ⟨_, W, hW, _, hEdges⟩ := hp
    have he' : e ∈ E(P) := he.1
    have hf' : f ∈ E(P) := hf.1
    rw [hEdges] at he' hf'
    exact unique_inc_first hW he' hf' (show P.Inc e u from he.2) (show P.Inc f u from hf.2)
  ext x
  change (x ∈ V(P) ∧ vertexDegree P' x ≤ 1) ↔ x ∈ ({a, b} : Set V)
  rw [hDegree]
  constructor
  · rintro ⟨hx, hdeg⟩
    by_contra hne
    have hxa : x ≠ a := fun e => hne (Or.inl e)
    have hxb : x ≠ b := fun e => hne (Or.inr e)
    obtain ⟨A, B, hAP, hBP, hA, hB, _, _, hDis⟩ := h.exists_split_at hx
    obtain ⟨e, he, he'⟩ := hA.symm.exists_inc_left_of_ne hxa
    obtain ⟨f, hf, hf'⟩ := hB.exists_inc_left_of_ne hxb
    have hEF : ({e, f} : Set E) ⊆ incidentEdges P' x := by
      rintro _ (rfl | rfl)
      · exact ⟨hAP.edgeSet_mono he, he'.mono hAP⟩
      · exact ⟨hBP.edgeSet_mono hf, hf'.mono hBP⟩
    have hcard := ncard_le_ncard hEF (toFinite _)
    have hef : e ≠ f := fun y => disjoint_left.mp hDis he (y.symm ▸ hf)
    rw [ncard_pair hef] at hcard
    omega
  · rintro (rfl | rfl)
    · exact ⟨h.left_mem, hEnd h⟩
    · exact ⟨h.right_mem, hEnd h.symm⟩

private theorem familyUnion_isGraphConnected {V E : Type}
    {G P : Graph V E} {a b : V} (hP : IsGraphPathWithEnds G P a b) : IsGraphConnected P := by
  refine ⟨⟨a, hP.left_mem⟩, fun x hx y hy => ?_⟩
  obtain ⟨Q, hQP, hQ, _⟩ := hP.exists_subpath hx hy
  obtain ⟨_, W, _, _, _⟩ := hQ
  exact ⟨W.mono hQP⟩

private theorem graphComponent_terminals {V E : Type} [Finite V] [Finite E]
    {L P : Graph V E} {a b : V} (hC : IsGraphComponent P L) (hp : IsGraphPathWithEnds L P a b) :
    terminals (finiteGraphHypergraph L) ∩ V(P) = {a, b} := by
  let L' := finiteGraphHypergraph L
  let P' := finiteGraphHypergraph P
  have hLg : L'.IsGraph := GM16.isGraph_ofGraph L (toFinite _) (toFinite _)
  have hComp : IsComponentOf L' P' :=
    (Final.isGraphComponent_iff_isComponentOf (toFinite _) (toFinite _) (toFinite _) (toFinite _)).mp hC
  have hPath : IsPathGraph P' :=
    (Final.isGraphPath_iff_isPathGraph hp.le (toFinite _) (toFinite _)).mp ⟨a, b, hp⟩
  rw [← graphPath_terminals hp]
  ext x
  change (x ∈ terminals L' ∧ x ∈ V(P)) ↔ x ∈ terminals P'
  by_cases hx : x ∈ V(P)
  · rw [and_iff_left hx, mem_terminals_iff_of_isComponentOf hLg hComp hPath hx]
    change _ ↔ x ∈ V(P) ∧ vertexDegree P' x ≤ 1
    rw [vertexDegree_eq_ncard_incidentEdges hPath.2.2.2.1, and_iff_right hx]
  · exact iff_of_false (fun h => hx h.2) (fun h => hx h.1)

/-- A disjoint family of labelled paths is a hypergraph linkage with
exactly the prescribed endpoint pairs. -/
theorem graphFamilyUnion_isLinkage_pattern {V E I : Type} [Finite V] [Finite E]
    {G : Graph V E} {P : I → Graph V E} {a b : I → V}
    (hP : ∀ i, IsGraphPathWithEnds G (P i) (a i) (b i))
    (hDis : Pairwise fun i j => Disjoint V(P i) V(P j)) :
    IsLinkage (finiteGraphHypergraph G) (finiteGraphHypergraph (graphFamilyUnion G P)) ∧
    linkagePattern (finiteGraphHypergraph (graphFamilyUnion G P)) = range (fun i => ({a i, b i} : Set V)) := by
  let L := graphFamilyUnion G P
  have hSub : ∀ Q ∈ range P, Q ≤ G := by rintro _ ⟨i, rfl⟩; exact (hP i).le
  have hLG : L ≤ G := subgraphSUnion_le hSub
  have hPComp := graphComponents_graphFamilyUnion (fun i => (hP i).le)
    (fun i => familyUnion_isGraphConnected (hP i)) hDis
  have hPLe (i : I) : P i ≤ L := le_subgraphSUnion hSub (mem_range_self i)
  have hg : Final.IsLinkage G L := by
    refine ⟨hLG, fun Q hQ => ?_⟩
    obtain ⟨i, rfl⟩ := hPComp ▸ hQ
    exact ⟨a i, b i, (hP i).of_le (hPLe i)⟩
  have hLink := (Final.isLinkage_iff (toFinite _) (toFinite _) (toFinite _) (toFinite _)).mp hg
  refine ⟨hLink, ?_⟩
  change linkagePattern (Hypergraph.ofGraph L (toFinite _) (toFinite _)) = _
  rw [← Final.linkagePattern_eq_of_isLinkage (toFinite _) (toFinite _) (toFinite _) (toFinite _) hg]
  have hTerm := Final.terminals_eq L (toFinite _) (toFinite _)
  ext Z
  change (Z.Nonempty ∧ ∃ Q ∈ graphComponents L, Z = V(Q) ∩ Final.terminals L) ↔ _
  have hC (i : I) : IsGraphComponent (P i) L := by
    change P i ∈ graphComponents (graphFamilyUnion G P)
    rw [hPComp]
    exact mem_range_self i
  rw [hPComp, hTerm]
  constructor
  · rintro ⟨_, _, ⟨i, rfl⟩, hZ⟩
    exact ⟨i, (graphComponent_terminals (hC i) ((hP i).of_le (hPLe i))).symm.trans
      ((inter_comm _ _).trans hZ.symm)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨a i, Or.inl rfl⟩, P i, mem_range_self i,
      (graphComponent_terminals (hC i) ((hP i).of_le (hPLe i))).symm.trans (inter_comm _ _)⟩

/-- A competing linkage with the prescribed pattern has one component
for each pair. The components use exactly the competing edges. -/
theorem exists_graph_path_family_of_linkagePattern {V E I : Type} [Finite V] [Finite E]
    {G : Graph V E} {L : Hypergraph V E} (hL : IsLinkage (finiteGraphHypergraph G) L)
    (a b : I → V) (hPattern : linkagePattern L = range (fun i => ({a i, b i} : Set V)))
    (hDistinct : Function.Injective (fun i => ({a i, b i} : Set V))) :
    ∃ P : I → Graph V E, (∀ i, IsGraphPathWithEnds G (P i) (a i) (b i)) ∧
      (Pairwise fun i j => Disjoint V(P i) V(P j)) ∧ (⋃ i, E(P i)) = L.edgeSet := by
  classical
  let M := GM17.toGraph L hL.2.1
  have hML : finiteGraphHypergraph M = L := GM17.ofGraph_toGraph L hL.2.1 (toFinite _) (toFinite _)
  have hM : Final.IsLinkage G M := by
    apply (Final.isLinkage_iff (toFinite _) (toFinite _) (toFinite _) (toFinite _)).mpr
    change IsLinkage (finiteGraphHypergraph G) (finiteGraphHypergraph M)
    rw [hML]
    exact hL
  have hMPattern : Final.linkagePattern M = range (fun i => ({a i, b i} : Set V)) := by
    rw [Final.linkagePattern_eq_of_isLinkage (toFinite _) (toFinite _) (toFinite _) (toFinite _) hM]
    change linkagePattern (finiteGraphHypergraph M) = _
    rwa [hML]
  have hMTerm : Final.terminals M = terminals L := by
    rw [Final.terminals_eq M (toFinite _) (toFinite _)]
    change terminals (finiteGraphHypergraph M) = _
    rw [hML]
  have hFind (i : I) : ∃ P : Graph V E, IsGraphComponent P M ∧ {a i, b i} = V(P) ∩ terminals L := by
    have h : ({a i, b i} : Set V) ∈ Final.linkagePattern M := hMPattern.symm ▸ mem_range_self i
    obtain ⟨_, P, hP, he⟩ := h
    exact ⟨P, hP, he.trans (congrArg _ hMTerm)⟩
  choose P hComp hEnds using hFind
  have hP (i : I) : IsGraphPathWithEnds G (P i) (a i) (b i) := by
    obtain ⟨x, y, h⟩ := hM.2 _ (hComp i)
    have hp := graphComponent_terminals (hComp i) h
    rw [hML, inter_comm, ← hEnds i] at hp
    rcases pair_eq_pair_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.mono hM.1
    · exact h.symm.mono hM.1
  have hinj : Function.Injective P := by
    intro i j e
    exact hDistinct ((hEnds i).trans ((congrArg (fun C => V(C) ∩ terminals L) e).trans (hEnds j).symm))
  refine ⟨P, hP, fun _ _ hne => (hComp _).disjoint_vertexSet_of_ne (hComp _) (hinj.ne hne), ?_⟩
  change (⋃ i, E(P i)) = E(M)
  refine Subset.antisymm (iUnion_subset fun i => (hComp i).1.edgeSet_mono) ?_
  intro e he
  obtain ⟨x, y, hxy⟩ := M.exists_isLink_of_mem_edgeSet he
  let C := compOf M x
  have hC : IsGraphComponent C M := isGraphComponent_compOf hxy.left_mem
  have hx : x ∈ V(C) := self_mem_reachSet hxy.left_mem
  obtain ⟨u, v, hp⟩ := hM.2 C hC
  have hCT := graphComponent_terminals hC hp
  rw [hML] at hCT
  have hBlock : ({u, v} : Set V) ∈ Final.linkagePattern M := by
    exact ⟨⟨u, Or.inl rfl⟩, C, hC, hCT.symm.trans ((inter_comm _ _).trans (congrArg _ hMTerm.symm))⟩
  obtain ⟨i, hi⟩ := hMPattern ▸ hBlock
  have huC : u ∈ V(C) := hp.left_mem
  have huP : u ∈ V(P i) := by
    change ({a i, b i} : Set V) = {u, v} at hi
    have hu : u ∈ ({a i, b i} : Set V) := by rw [hi]; exact Or.inl rfl
    exact ((hEnds i) ▸ hu : u ∈ V(P i) ∩ terminals L).1
  have hPC : P i = C := (hComp i).eq_of_mem_mem hC huP huC
  exact mem_iUnion.mpr ⟨i, hPC.symm ▸ ((hC.isLink_iff_of_mem hx).mpr hxy).edge_mem⟩

private theorem finiteGraphHypergraph_union {V E : Type} [Finite V] [Finite E]
    {G L B : Graph V E} (hL : L ≤ G) (hB : B ≤ G) :
    finiteGraphHypergraph (subgraphUnion G L B) = finiteGraphHypergraph L ∪ finiteGraphHypergraph B := by
  apply Hypergraph.ext
  · rfl
  · exact edgeSet_subgraphUnion hL hB
  · funext e x
    apply propext
    change (∃ y, (subgraphUnion G L B).IsLink e x y) ↔ (∃ y, L.IsLink e x y) ∨ ∃ y, B.IsLink e x y
    simp only [subgraphUnion_isLink hL hB, exists_or]

/-- The union of a minimum-disagreement family of `r` prescribed paths
with disjoint comparison paths has treewidth bounded in terms of `r`.
Every comparison path must meet the prescribed family. -/
theorem treeWidthPlusOne_le_of_graph_minimum_disagreement (r : ℕ) :
    ∃ w : ℕ, ∀ {V E : Type} [Finite V] [Finite E] {G : Graph V E}
      {m : ℕ} {a b : Fin r → V} {c d : Fin m → V}
      (P : Fin r → Graph V E) (C : Fin m → Graph V E),
      (∀ i, IsGraphPathWithEnds G (P i) (a i) (b i)) →
      (∀ j, IsGraphPathWithEnds G (C j) (c j) (d j)) →
      (Pairwise fun i j => Disjoint V(P i) V(P j)) →
      (Pairwise fun i j => Disjoint V(C i) V(C j)) →
      (∀ j, (V(C j) ∩ V(graphFamilyUnion G P)).Nonempty) →
      (∀ Q : Fin r → Graph V E, (∀ i, IsGraphPathWithEnds G (Q i) (a i) (b i)) →
        (Pairwise fun i j => Disjoint V(Q i) V(Q j)) →
        ((⋃ i, E(P i)) \ (⋃ j, E(C j))).ncard ≤ ((⋃ i, E(Q i)) \ (⋃ j, E(C j))).ncard) →
      GM10.treeWidthPlusOne (finiteGraphHypergraph
        (subgraphUnion G (graphFamilyUnion G P) (graphFamilyUnion G C))) ≤ w + 1 := by
  obtain ⟨w, hw⟩ := treeWidthPlusOne_le_of_minimum_disagreement_on_path_family (2 * r)
  refine ⟨w, ?_⟩
  intro V E _ _ G m a b c d P C hP hC hPd hCd hMeet hMin
  let L := graphFamilyUnion G P
  let B := graphFamilyUnion G C
  have hLG : L ≤ G := subgraphSUnion_le (by rintro _ ⟨i, rfl⟩; exact (hP i).le)
  have hBG : B ≤ G := subgraphSUnion_le (by rintro _ ⟨j, rfl⟩; exact (hC j).le)
  let H := subgraphUnion G L B
  have hHG : H ≤ G := subgraphUnion_le hLG hBG
  have hHL : L ≤ H := le_subgraphUnion_left hLG hBG
  have hHB : B ≤ H := le_subgraphUnion_right hLG hBG
  let H' := finiteGraphHypergraph H
  let L' := finiteGraphHypergraph L
  let B' := finiteGraphHypergraph B
  have hH : H'.IsGraph := GM16.isGraph_ofGraph H (toFinite _) (toFinite _)
  have hLG' : IsLinkage (finiteGraphHypergraph G) L' := (graphFamilyUnion_isLinkage_pattern hP hPd).1
  have hPattern : linkagePattern L' = range (fun i => ({a i, b i} : Set V)) :=
    (graphFamilyUnion_isLinkage_pattern hP hPd).2
  have hL : IsLinkage H' L' := hLG'.mono_ambient (GM17.ofGraph_le hHL (toFinite _) (toFinite _)
    (toFinite _) (toFinite _))
  have hB : IsLinkage H' B' := ((graphFamilyUnion_isLinkage_pattern hC hCd).1).mono_ambient
    (GM17.ofGraph_le hHB (toFinite _) (toFinite _) (toFinite _) (toFinite _))
  have ha : Function.Injective a := by
    intro i j he
    by_contra hne
    exact disjoint_left.mp (hPd hne) (hP i).left_mem (he.symm ▸ (hP j).left_mem)
  have hb : Function.Injective b := by
    intro i j he
    by_contra hne
    exact disjoint_left.mp (hPd hne) (hP i).right_mem (he.symm ▸ (hP j).right_mem)
  have hPairs : Function.Injective (fun i => ({a i, b i} : Set V)) := by
    intro i j he
    by_contra hne
    change ({a i, b i} : Set V) = {a j, b j} at he
    have hv : a i ∈ ({a j, b j} : Set V) := by rw [← he]; exact Or.inl rfl
    have hv' : a i ∈ V(P j) := hv.elim (fun h => h.symm ▸ (hP j).left_mem)
      (fun h => h.symm ▸ (hP j).right_mem)
    exact disjoint_left.mp (hPd hne) (hP i).left_mem hv'
  have hTerm : terminals L' ⊆ range a ∪ range b := by
    rw [hL.terminals_eq_sUnion_linkagePattern, hPattern]
    intro x hx
    obtain ⟨_, ⟨i, rfl⟩, hx⟩ := mem_sUnion.mp hx
    exact hx.elim (fun h => Or.inl ⟨i, h.symm⟩) (fun h => Or.inr ⟨i, h.symm⟩)
  have hCard : (terminals L').ncard ≤ 2 * r := by
    refine (ncard_le_ncard hTerm).trans ?_
    have h := ncard_union_le (range a) (range b)
    rw [ncard_range_of_injective ha, ncard_range_of_injective hb, Nat.card_fin] at h
    omega
  refine hw hH ⟨hL, hCard⟩ hB (finiteGraphHypergraph_union hLG hBG) ?_ ?_
  · intro y hy
    have hyB : y ∈ V(B) := by
      have h := hy.1
      change y ∈ V(H) at h
      rw [vertexSet_subgraphUnion] at h
      exact h.resolve_left hy.2
    obtain ⟨i, hiy⟩ := familyUnion_mem_vertices.mp hyB
    obtain ⟨z, hzC, hzL⟩ := hMeet i
    obtain ⟨W⟩ := (familyUnion_isGraphConnected (hC i)).2 y hiy z hzC
    have hin : C i ≤ B := le_subgraphSUnion (by rintro _ ⟨j, rfl⟩; exact (hC j).le) (mem_range_self i)
    exact ⟨z, hzL, GM12.graphWalk_skeleton_reachable (toFinite _) (toFinite _) (W.mono hin)⟩
  · intro Q hQ hpat
    have hQG := hQ.mono_ambient (hQ.1.trans (GM17.ofGraph_le hHG (toFinite _) (toFinite _)
      (toFinite _) (toFinite _)))
    obtain ⟨F, hF, hFd, hEdges⟩ := exists_graph_path_family_of_linkagePattern hQG a b
      (hpat.trans hPattern) hPairs
    change (E(L) \ E(B)).ncard ≤ (Q.edgeSet \ E(B)).ncard
    rw [familyUnion_edges (fun i => (hP i).le), familyUnion_edges (fun j => (hC j).le), ← hEdges]
    exact hMin F hF hFd

/-- Deleting one edge of a labelled circuit leaves a path through all
its vertices and retains exactly the other edge labels. -/
theorem exists_graph_path_of_circuit_cut {V E : Type} {G C : Graph V E}
    (hC : IsGraphCircuit G C) {e : E} (he : e ∈ E(C)) :
    ∃ (a b : V) (P : Graph V E), P ≤ C ∧ IsGraphPathWithEnds G P a b ∧
      V(P) = V(C) ∧ E(P) = E(C) \ {e} := by
  classical
  obtain ⟨hCG, u, W, hW, _, hV, hE⟩ := hC
  have heW : e ∈ W.edges := by simpa only [hE, mem_ofPred_eq] using he
  obtain ⟨x, y, A, hxy, B, hSplit⟩ := GM07.exists_split_at_edge W heW
  let U := B.append A
  let P := walkSubgraph U
  have hTail : (A.support.tail ++ B.support).Nodup := by
    have h := hW.1
    rw [hSplit, GraphWalk.support_append, A.support_eq_cons] at h
    exact h
  have hU : U.IsSimple := by
    change (B.append A).support.Nodup
    rw [GraphWalk.support_append]
    exact List.perm_append_comm.nodup_iff.mp hTail
  have hNo : e ∉ U.edges := by
    have h := hW.2
    rw [hSplit, GraphWalk.edges_append] at h
    change (A.edges ++ (e :: B.edges)).Nodup at h
    have h' := List.nodup_append.mp h
    change e ∉ (B.append A).edges
    rw [GraphWalk.edges_append]
    exact fun hu => (List.mem_append.mp hu).elim (List.nodup_cons.mp h'.2.1).1
      (fun ha => h'.2.2 _ ha _ List.mem_cons_self rfl)
  have hP : P ≤ C := walkSubgraph_le U
  refine ⟨y, x, P, hP, (isGraphPathWithEnds_walkSubgraph hU).mono hCG, ?_, ?_⟩
  · rw [vertexSet_walkSubgraph, hV, hSplit]
    ext z
    change z ∈ (B.append A).support ↔ z ∈ (A.append (.cons hxy B)).support
    simp only [GraphWalk.mem_support_append, GraphWalk.support, List.mem_cons]
    exact ⟨fun h => h.elim (fun h => Or.inr (Or.inr h)) Or.inl,
      fun h => h.elim Or.inr (fun h => h.elim (fun e => Or.inr (e.symm ▸ A.end_mem_support)) Or.inl)⟩
  · rw [edgeSet_walkSubgraph, hE, hSplit]
    ext f
    change f ∈ (B.append A).edges ↔ f ∈ (A.append (.cons hxy B)).edges ∧ f ≠ e
    simp only [GraphWalk.edges_append, GraphWalk.edges, List.mem_append, List.mem_cons]
    refine ⟨fun hf => ⟨hf.elim (fun h => Or.inr (Or.inr h)) Or.inl, ?_⟩, ?_⟩
    · intro h
      apply hNo
      change e ∈ (B.append A).edges
      rwa [GraphWalk.edges_append, List.mem_append, ← h]
    · rintro ⟨hf, hne⟩
      exact hf.elim Or.inr (fun h => Or.inl (h.resolve_left hne))

/-- A circuit meeting two different paths of a disjoint family has an
edge outside the family. -/
theorem circuit_has_edge_off_graph_family {V E I : Type} {G C : Graph V E}
    {P : I → Graph V E} {a b : I → V} (hC : IsGraphCircuit G C)
    (hP : ∀ i, IsGraphPathWithEnds G (P i) (a i) (b i))
    (hDis : Pairwise fun i j => Disjoint V(P i) V(P j))
    {i j : I} (hij : i ≠ j) (hi : (V(C) ∩ V(P i)).Nonempty) (hj : (V(C) ∩ V(P j)).Nonempty) :
    (E(C) \ (⋃ i, E(P i))).Nonempty := by
  classical
  obtain ⟨x, hxC, hx⟩ := hi
  obtain ⟨y, hyC, hy⟩ := hj
  by_contra hn
  have hEdge : E(C) ⊆ ⋃ i, E(P i) := fun e he => Classical.byContradiction (fun h => hn ⟨e, he, h⟩)
  have hStay {s t : V} (W : GraphWalk C s t) (hs : s ∈ V(P i)) : t ∈ V(P i) := by
    induction W with
    | nil => exact hs
    | cons h W ih =>
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hEdge h.edge_mem)
      have hLink := ((hP k).le.isLink_iff hk).mpr (h.mono hC.1)
      have hik : i = k := Classical.byContradiction fun h => disjoint_left.mp (hDis h) hs hLink.left_mem
      exact ih (hik.symm ▸ hLink.right_mem)
  obtain ⟨_, _, W, _, _, hV, _⟩ := hC
  have hx' : x ∈ W.support := by simpa only [hV, mem_ofPred_eq] using hxC
  have hy' : y ∈ W.support := by simpa only [hV, mem_ofPred_eq] using hyC
  obtain ⟨A, _, _⟩ := W.exists_append_of_mem hx'
  obtain ⟨B, _, _⟩ := W.exists_append_of_mem hy'
  exact disjoint_left.mp (hDis hij) (hStay (A.reverse.append B) hx) hy

/-- Cut a non-linkage edge from each ring of a minimum prescribed
family. The cut rings retain their vertices and their union with the
minimum family has bounded treewidth. -/
theorem exists_bounded_width_comparison_paths (r : ℕ) :
    ∃ w : ℕ, ∀ {V E : Type} [Finite V] [Finite E] {G : Graph V E}
      {m : ℕ} {a b : Fin r → V} (P : Fin r → Graph V E) (C : Fin m → Graph V E),
      (∀ i, IsGraphPathWithEnds G (P i) (a i) (b i)) →
      (∀ j, IsGraphCircuit G (C j)) →
      (Pairwise fun i j => Disjoint V(P i) V(P j)) →
      (Pairwise fun i j => Disjoint V(C i) V(C j)) →
      (∀ j, ∃ i k, i ≠ k ∧ (V(C j) ∩ V(P i)).Nonempty ∧ (V(C j) ∩ V(P k)).Nonempty) →
      (∀ Q : Fin r → Graph V E, (∀ i, IsGraphPathWithEnds G (Q i) (a i) (b i)) →
        (Pairwise fun i j => Disjoint V(Q i) V(Q j)) → totalUnionEdges C P ≤ totalUnionEdges C Q) →
      ∃ (x y : Fin m → V) (D : Fin m → Graph V E), (∀ j, D j ≤ C j) ∧
        (∀ j, IsGraphPathWithEnds G (D j) (x j) (y j)) ∧ (∀ j, V(D j) = V(C j)) ∧
        GM10.treeWidthPlusOne (finiteGraphHypergraph
          (subgraphUnion G (graphFamilyUnion G P) (graphFamilyUnion G D))) ≤ w + 1 := by
  classical
  obtain ⟨w, hw⟩ := treeWidthPlusOne_le_of_graph_minimum_disagreement r
  refine ⟨w, ?_⟩
  intro V E _ _ G m a b P C hP hC hPd hCd hMeet hMin
  have hOff (j : Fin m) : (E(C j) \ (⋃ i, E(P i))).Nonempty := by
    obtain ⟨i, k, hik, hi, hk⟩ := hMeet j
    exact circuit_has_edge_off_graph_family (hC j) hP hPd hik hi hk
  choose e he using hOff
  choose x y D hDC hD hDV hDE using fun j => exists_graph_path_of_circuit_cut (hC j) (he j).1
  have hDd : Pairwise fun i j => Disjoint V(D i) V(D j) := fun i j h => by
    change Disjoint V(D i) V(D j)
    rw [hDV, hDV]
    exact hCd h
  have hDM (j : Fin m) : (V(D j) ∩ V(graphFamilyUnion G P)).Nonempty := by
    obtain ⟨i, _, _, ⟨z, hzC, hzP⟩, _⟩ := hMeet j
    exact ⟨z, (hDV j).symm ▸ hzC, familyUnion_mem_vertices.mpr ⟨i, hzP⟩⟩
  let R : Set E := ⋃ j, E(C j)
  let R' : Set E := ⋃ j, E(D j)
  have hSub : R' ⊆ R := iUnion_mono fun j => (hDC j).edgeSet_mono
  have hDiff : (⋃ i, E(P i)) \ R' = (⋃ i, E(P i)) \ R := by
    refine Subset.antisymm ?_ (sdiff_subset_sdiff_right hSub)
    rintro f ⟨hf, hfD⟩
    refine ⟨hf, fun hfC => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hfC
    exact hfD (mem_iUnion.mpr ⟨j, (hDE j).symm ▸ ⟨hj, fun eq => (he j).2 (eq ▸ hf)⟩⟩)
  refine ⟨x, y, D, hDC, hD, hDV, hw P D hP hD hPd hDd hDM ?_⟩
  intro Q hQ hQd
  have hScore := hMin Q hQ hQd
  change (R ∪ (⋃ i, E(P i))).ncard ≤ (R ∪ (⋃ i, E(Q i))).ncard at hScore
  have hSum (F : Set E) : (R ∪ F).ncard = R.ncard + (F \ R).ncard := by
    rw [← union_sdiff_self, ncard_union_eq disjoint_sdiff_right]
  rw [hSum, hSum] at hScore
  change ((⋃ i, E(P i)) \ R').ncard ≤ ((⋃ i, E(Q i)) \ R').ncard
  rw [hDiff]
  exact (Nat.le_of_add_le_add_left hScore).trans (ncard_le_ncard (sdiff_subset_sdiff_right hSub))

end Paper2.ExtTW2022
