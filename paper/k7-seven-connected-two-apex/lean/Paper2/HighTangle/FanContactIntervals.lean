module

public import Paper2.HighTangle.AnnulusPartition
public import Paper2.HighTangle.FanRimQuotient

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V W : Type} {G : SimpleGraph V}

/-- A connected subpath of a simple path occupies one interval of its
vertices. The edges must come from the path, including when it has chords. -/
theorem between_vertices_of_subpath {a b u v : V} (P : G.Walk a b) (hP : P.IsPath)
    (Q : G.Walk u v) (hQ : ∀ e ∈ Q.edges, e ∈ P.edges)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ P.length)
    (hi : P.getVert i ∈ Q.support) (hEnd : P.getVert k ∈ Q.support) : P.getVert j ∈ Q.support := by
  let K := Q.toSubgraph.spanningCoe
  let L : SourceLinkage G {a} {b} :=
    { finish := fun _ => b
      finish_mem := fun _ => rfl
      walk := fun z => P.copy (show a = z.val from z.2.symm) rfl
      isPath := fun _ => (P.isPath_copy _ _).2 hP
      disjoint := fun _ _ h => (h (Subsingleton.elim _ _)).elim }
  let base : ({a} : Set V) := ⟨a, rfl⟩
  have hEdges : K.edgeSet ⊆ L.edges := by
    intro e he
    have heQ : e ∈ Q.edges := by
      change e ∈ Q.toSubgraph.spanningCoe.edgeSet at he
      rwa [Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph] at he
    exact mem_iUnion.2 ⟨base, hQ e heQ⟩
  let inc : Q.toSubgraph.coe →g K := ⟨Subtype.val, fun h => h⟩
  have reach : K.Reachable (P.getVert i) (P.getVert k) :=
    (Q.toSubgraph_connected.preconnected ⟨_, Q.mem_verts_toSubgraph.2 hi⟩
      ⟨_, Q.mem_verts_toSubgraph.2 hEnd⟩).map inc
  obtain ⟨U⟩ : K.Reachable (P.getVert i) (P.getVert j) :=
    linkage_subgraph_component_interval L hEdges base hij hjk hk reach
  by_cases h : P.getVert i = P.getVert j
  · exact h ▸ hi
  · have hp : ¬ U.Nil := fun e => h e.eq
    have he : s(U.penultimate, P.getVert j) ∈ K.edgeSet := K.mem_edgeSet.2 (U.adj_penultimate hp)
    change _ ∈ Q.toSubgraph.spanningCoe.edgeSet at he
    rw [Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph] at he
    exact Q.snd_mem_support_of_mem_edges he

/-- A quotient supported on common path segments meets each original
path fibre in consecutive positions. -/
theorem contact_fibres_are_intervals {ι : Type} (p : V → W) (block : ι → W)
    (B : ι → Set V) (fibres : ∀ i, p ⁻¹' {block i} = B i)
    (fixed : ∀ v, (∀ i, v ∉ B i) → p ⁻¹' {p v} = {v})
    (a b : ι → V) (Q : ∀ i, G.Walk (a i) (b i)) (hB : ∀ i, walkVertices (Q i) = B i)
    {x y : V} (P : G.Walk x y) (hp : P.IsPath)
    (shared : ∀ i, (B i ∩ walkVertices P).Nonempty → ∀ e ∈ (Q i).edges, e ∈ P.edges) :
    ∀ i j k : ℕ, i ≤ j → j ≤ k → k ≤ P.length →
      p (P.getVert i) = p (P.getVert k) → p (P.getVert j) = p (P.getVert i) := by
  intro i j k hij hjk hk eq
  by_cases h : ∃ o, P.getVert i ∈ B o
  · obtain ⟨o, ho⟩ := h
    have hio : p (P.getVert i) = block o := by
      change P.getVert i ∈ p ⁻¹' {block o}
      rwa [fibres o]
    have hko : P.getVert k ∈ B o := fibres o ▸ eq.symm.trans hio
    have hmeet : (B o ∩ walkVertices P).Nonempty := ⟨_, ho, P.getVert_mem_support i⟩
    have hiQ : P.getVert i ∈ walkVertices (Q o) := (hB o).symm ▸ ho
    have hkQ : P.getVert k ∈ walkVertices (Q o) := (hB o).symm ▸ hko
    have hjo : P.getVert j ∈ walkVertices (Q o) :=
      between_vertices_of_subpath P hp (Q o) (shared o hmeet) hij hjk hk hiQ hkQ
    have hm : p (P.getVert j) = block o := by
      change P.getVert j ∈ p ⁻¹' {block o}
      rwa [fibres o, ← hB o]
    exact hm.trans hio.symm
  · have hsame : P.getVert k ∈ p ⁻¹' {p (P.getVert i)} := eq.symm
    rw [fixed _ (fun o ho => h ⟨o, ho⟩)] at hsame
    have hik := hp.getVert_injOn (hij.trans (hjk.trans hk)) hk (show P.getVert k = P.getVert i from hsame).symm
    have hji : j = i := by omega
    rw [hji]

/-- Rebase a cycle at an edge whose ends have distinct quotient vertices.
The rebasing keeps the same drawn circle and all original edges. -/
theorem rebase_cycle_at_distinct_fibres [Finite W] (p : V → W) {x : V}
    (C : G.Walk x x) (hc : C.IsCycle) (hsize : 2 ≤ (p '' walkVertices C).ncard) :
    ∃ y : V, ∃ D : G.Walk y y, D.IsCycle ∧ p D.penultimate ≠ p y ∧
      walkVertices D = walkVertices C ∧ (∀ e, e ∈ D.edges ↔ e ∈ C.edges) ∧
      ∀ d : GraphMinor.HP25.PlaneEmbedding G univ,
        d.cycleImage D.support.dropLast = d.cycleImage C.support.dropLast := by
  classical
  have hEdge : ∃ i < C.length, p (C.getVert i) ≠ p (C.getVert (i + 1)) := by
    by_contra! h
    have same (i : ℕ) (hi : i ≤ C.length) : p (C.getVert i) = p x := by
      induction i with
      | zero => exact congrArg p (Walk.getVert_zero C)
      | succ i ih => exact (h i (by omega)).symm.trans (ih (by omega))
    have hsub : (p '' walkVertices C).Subsingleton := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 ha
      obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.1 hb
      exact (same i hi).trans (same j hj).symm
    have hcard := ncard_le_one_iff_subsingleton.2 hsub
    omega
  obtain ⟨i, hi, he⟩ := hEdge
  by_cases hLast : i + 1 = C.length
  · have heq : i = C.length - 1 := by omega
    have hi0 : C.getVert (i + 1) = x := by rw [hLast, Walk.getVert_length]
    have hne : p C.penultimate ≠ p x := by
      rw [hi0] at he
      simpa only [heq, Walk.penultimate] using he
    exact ⟨x, C, hc, hne, rfl, fun _ => Iff.rfl, fun _ => rfl⟩
  have hi' : i + 1 < C.length := by omega
  let y := C.getVert (i + 1)
  let hy : y ∈ C.support := C.getVert_mem_support _
  let D := C.rotate y hy
  have hpre : (C.takeUntil y hy).length = i + 1 := by
    have hle : (C.takeUntil y hy).length ≤ i + 1 :=
      le_of_not_gt fun h => C.getVert_lt_length_takeUntil_ne hy h rfl
    exact cycle_vertex_inj hc (hle.trans_lt hi') hi' (C.getVert_length_takeUntil hy)
  have hpost : (C.dropUntil y hy).length = C.length - (i + 1) := by
    have hh := congrArg Walk.length (C.take_spec hy)
    rw [Walk.length_append, hpre] at hh
    omega
  have last : D.penultimate = C.getVert i := by
    change ((C.dropUntil y hy).append (C.takeUntil y hy)).getVert (D.length - 1) = _
    have hDlen : D.length = C.length := Walk.length_rotate ..
    rw [hDlen, Walk.getVert_append, ite_eq_right (by rw [hpost]; omega), hpost]
    rw [show C.length - 1 - (C.length - (i + 1)) = i from by omega]
    exact C.getVert_takeUntil hy (by rw [hpre]; omega)
  refine ⟨y, D, hc.rotate hy, last.symm ▸ he, Set.ext fun _ => Walk.mem_support_rotate_iff ..,
    fun e => (C.rotate_edges y hy).mem_iff, fun d => cycle_image_rotate_walk d C hc hy⟩

/-- Contract the actual contact paths on a cycle already cut between two
fibres, preserving the order of positions in distinct fibres. -/
theorem project_cycle_of_contact_paths [Finite W] {ι : Type} (p : V → W) (block : ι → W)
    (B : ι → Set V) (fibres : ∀ i, p ⁻¹' {block i} = B i)
    (fixed : ∀ v, (∀ i, v ∉ B i) → p ⁻¹' {p v} = {v})
    (a b : ι → V) (Q : ∀ i, G.Walk (a i) (b i)) (hB : ∀ i, walkVertices (Q i) = B i)
    {x : V} (C : G.Walk x x) (hc : C.IsCycle) (hsize : 3 ≤ (p '' walkVertices C).ncard)
    (hcut : p C.penultimate ≠ p x)
    (shared : ∀ i, (B i ∩ walkVertices C).Nonempty → ∀ e ∈ (Q i).edges, e ∈ C.edges) :
    ∃ E : (quotientGraph G p).Walk (p x) (p x),
      E.IsCycle ∧ walkVertices E = p '' walkVertices C ∧
      (∀ e ∈ E.edges, ∃ e' ∈ C.edges, Sym2.map p e' = e) ∧
      ∀ i j : ℕ, i < j → j < C.length → p (C.getVert i) ≠ p (C.getVert j) →
        ∃ k l : ℕ, k < l ∧ l < E.length ∧
          E.getVert k = p (C.getVert i) ∧ E.getVert l = p (C.getVert j) := by
  have hDE : C.edges = C.dropLast.edges ++ [s(C.penultimate, x)] := by
    rw [← List.concat_eq_append, ← Walk.edges_concat C.dropLast (C.adj_penultimate hc.not_nil),
      Walk.concat_dropLast]
  have hDv : walkVertices C.dropLast ⊆ walkVertices C := by
    intro v hv
    change v ∈ C.support
    rw [← Walk.support_dropLast_concat hc.not_nil]
    exact List.mem_append_left _ hv
  have hShared (k : ι) (hk : (B k ∩ walkVertices C.dropLast).Nonempty) :
      ∀ e ∈ (Q k).edges, e ∈ C.dropLast.edges := by
    intro e he
    have heD := shared k (hk.mono (inter_subset_inter_right _ hDv)) e he
    rw [hDE, List.mem_append, List.mem_singleton] at heD
    refine heD.resolve_right ?_
    intro heq
    subst e
    have hu : C.penultimate ∈ B k := hB k ▸ (Q k).fst_mem_support_of_mem_edges he
    have hv : x ∈ B k := hB k ▸ (Q k).snd_mem_support_of_mem_edges he
    have heqU : C.penultimate ∈ p ⁻¹' {block k} := (fibres k).symm ▸ hu
    have heqV : x ∈ p ⁻¹' {block k} := (fibres k).symm ▸ hv
    exact hcut ((show p C.penultimate = block k from heqU).trans (show p x = block k from heqV).symm)
  have hInt : ∀ i j k : ℕ, i ≤ j → j ≤ k → k < C.length →
      p (C.getVert i) = p (C.getVert k) → p (C.getVert j) = p (C.getVert i) := by
    intro i j k hij hjk hk hpEq
    have hi := hij.trans_lt (hjk.trans_lt hk)
    have hj := hjk.trans_lt hk
    have hk' : k ≤ C.dropLast.length := by rw [Walk.length_dropLast]; omega
    have h := contact_fibres_are_intervals p block B fibres fixed a b Q hB
      C.dropLast hc.isPath_dropLast hShared i j k hij hjk hk' (by
        simpa only [Walk.getVert_dropLast hi, Walk.getVert_dropLast hk] using hpEq)
    simpa only [Walk.getVert_dropLast hi, Walk.getVert_dropLast hj] using h
  exact project_quotient_cycle p C hc hcut hInt hsize

/-- Choose a cut before projecting the working rim. -/
theorem project_cycle_by_contact_paths [Finite W] {ι : Type} (p : V → W) (block : ι → W)
    (B : ι → Set V) (fibres : ∀ i, p ⁻¹' {block i} = B i)
    (fixed : ∀ v, (∀ i, v ∉ B i) → p ⁻¹' {p v} = {v})
    (a b : ι → V) (Q : ∀ i, G.Walk (a i) (b i)) (hB : ∀ i, walkVertices (Q i) = B i)
    {x : V} (C : G.Walk x x) (hc : C.IsCycle) (hsize : 3 ≤ (p '' walkVertices C).ncard)
    (shared : ∀ i, (B i ∩ walkVertices C).Nonempty → ∀ e ∈ (Q i).edges, e ∈ C.edges) :
    ∃ y : V, ∃ D : G.Walk y y, ∃ E : (quotientGraph G p).Walk (p y) (p y),
      D.IsCycle ∧ walkVertices D = walkVertices C ∧ (∀ d : GraphMinor.HP25.PlaneEmbedding G univ,
        d.cycleImage D.support.dropLast = d.cycleImage C.support.dropLast) ∧
      E.IsCycle ∧ walkVertices E = p '' walkVertices C ∧
      (∀ e ∈ E.edges, ∃ e' ∈ C.edges, Sym2.map p e' = e) ∧
      ∀ i j : ℕ, i < j → j < D.length → p (D.getVert i) ≠ p (D.getVert j) →
        ∃ k l : ℕ, k < l ∧ l < E.length ∧
          E.getVert k = p (D.getVert i) ∧ E.getVert l = p (D.getVert j) := by
  obtain ⟨y, D, hd, hcut, hV, hE, hDraw⟩ := rebase_cycle_at_distinct_fibres p C hc (by omega)
  have sharedD k (hk : (B k ∩ walkVertices D).Nonempty) e (he : e ∈ (Q k).edges) : e ∈ D.edges :=
    (hE e).2 (shared k (hV ▸ hk) e he)
  obtain ⟨E, hCyc, hEV, hMap, hOrd⟩ :=
    project_cycle_of_contact_paths p block B fibres fixed a b Q hB D hd (hV.symm ▸ hsize) hcut sharedD
  refine ⟨y, D, E, hd, hV, hDraw, hCyc, hEV.trans (congrArg (Set.image p) hV), ?_, hOrd⟩
  intro e eMem
  obtain ⟨e', he', heq⟩ := hMap e eMem
  exact ⟨e', (hE e').1 he', heq⟩

end Paper2.HighTangle
