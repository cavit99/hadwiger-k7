import C21.BilightGlobal

/-! Two-vertex fragments and degree-five neighbourhoods at equality. -/

namespace C21.Graph.FiveConn

open RootedSeparation FragmentEnd

variable {G : Graph}

/-- A heavy two-vertex fragment forces a seven-vertex minor with twenty
edges. Only the orientation of cuts whose smaller shore has order two is
needed for this implication. -/
theorem pairLow (five : KConnected 5 G) (dense : 4 * G.n ≤ G.edges + 8)
    (free : ¬IsMinor k7minus G.graph)
    (seven : ∀ J : Graph, J.n = 7 → 20 ≤ J.edges → IsMinor k7minus J.graph)
    (oriented : ∀ P : FiveCut G, (∀ i, (P.openSide i).Nonempty) →
      2 ≤ density G (P.openSide false) → density G (P.openSide true) ≤ 1)
    (A : Finset (Fin G.n)) (frag : ProperFiveFragment G A) (size : A.card = 2) :
    density G A ≤ 1 := by
  classical
  by_contra! heavy
  obtain ⟨P,pa,_,proper⟩ := SixConnectivity.realize A frag
  let B := P.openSide true
  have low : density G B ≤ 1 := oriented P proper (by rw [pa]; omega)
  have counts := vertex_count P false
  change (P.openSide false).card + B.card + 5 = G.n at counts
  rw [pa,size] at counts
  have split := Finset.card_compl_add_card B
  rw [Fintype.card_fin] at split
  have order : Bᶜ.card = 7 := by omega
  have de := BilightGlobal.restriction_count (G := G) B
  have closed : 19 ≤ (BilightGlobal.restriction G Bᶜ).edges := by
    unfold density at low
    omega
  by_cases missing : ∃ i j : Fin 5, i ≠ j ∧ ¬G.graph.Adj (P.roots i) (P.roots j)
  · obtain ⟨i,j,ij,miss⟩ := missing
    obtain ⟨D,sub,_,bd,connected⟩ := BilightGlobal.fullComponent five (opposite_separated P true)
      (proper true) (proper false) (cutSide P true).boundary (le_of_eq (roots_card P.roots))
    have root (k : Fin 5) : P.roots k ∈ rootSet P.roots := (mem_roots _ _).mpr ⟨_,rfl⟩
    have keep (k : Fin 5) : P.roots k ∈ Bᶜ :=
      Finset.mem_compl.mpr (fun h => Finset.disjoint_left.mp (cutSide P true).disjoint h (root k))
    obtain ⟨J,_,n,count,minor,_⟩ := BilightGlobal.fillMissingEdgeLabelled Bᶜ D
      (Finset.disjoint_left.mpr (fun _ hd hb => Finset.mem_compl.mp hb (sub hd))) connected
      (keep i) (keep j) (bd ▸ root i) (bd ▸ root j) (P.roots.injective.ne ij) miss
    exact free ((seven J (n.trans order) (by omega)).trans minor)
  · have clique : rootGraph G P.roots = ⊤ := by
      ext i j
      change G.graph.Adj (P.roots i) (P.roots j) ↔ i ≠ j
      exact ⟨fun e h => e.ne (congrArg P.roots h),fun h => by_contra fun q => missing ⟨i,j,h,q⟩⟩
    have rootCount : edgeCount (rootGraph G P.roots) = 10 := by
      rw [clique,edgeCount,Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card]
      decide
    have cn := edge_count P false
    rw [pa,rootCount] at cn
    change G.incident A + G.incident B + 10 = G.edges at cn
    unfold density at heavy
    rw [size] at heavy
    exact free ((seven _ order (by omega)).trans (BilightGlobal.restriction_minor Bᶜ))

open Classical in
/-- The edge joining a pair is counted at both ends in the sum of their degrees. -/
theorem pairIncident (a b : Fin G.n) (ne : a ≠ b) :
    G.incident {a,b} + (if G.graph.Adj a b then 1 else 0) = G.deg a + G.deg b := by
  classical
  let I := fun t : Fin G.n => incidentEdges G.graph {t}
  have allEdges : incidentEdges G.graph {a,b} = I a ∪ I b := by
    ext e
    simp [I,mem_incidentEdges]
    tauto
  have common : I a ∩ I b = if G.graph.Adj a b then {s(a,b)} else ∅ := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      simp only [I,Finset.mem_inter,mem_incidentEdges,Finset.mem_singleton,exists_eq_left,
        Sym2.mem_iff]
      change ((G.graph.Adj i j ∧ _) ∧ (G.graph.Adj i j ∧ _)) ↔ _
      split_ifs with h
      · simp only [Finset.mem_singleton,Sym2.eq_iff]
        constructor
        · rintro ⟨⟨ed,h₁⟩,_,h₂⟩
          rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> simp_all [eq_comm]
        · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [h,h.symm]
      · simp only [Finset.not_mem_empty,iff_false]
        rintro ⟨⟨ed,h₁⟩,_,h₂⟩
        have ed' := ed.symm
        rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> simp_all
  have eq := Finset.card_union_add_card_inter (I a) (I b)
  rw [← allEdges,common] at eq
  have ia : (I a).card = G.deg a := BilightGlobal.incident_singleton_eq a
  have ib : (I b).card = G.deg b := BilightGlobal.incident_singleton_eq b
  rw [ia,ib] at eq
  change (incidentEdges G.graph {a,b}).card + _ = _
  split_ifs at eq ⊢ <;> simp_all

/-- The vertices of a low two-vertex fragment have degree five and exactly
three common neighbours. -/
theorem lowPair (five : KConnected 5 G) (A : Finset (Fin G.n))
    (size : A.card = 2) (bd : (G.boundary A).card = 5) (low : density G A ≤ 1) :
    density G A = 1 ∧ ∃ a b : Fin G.n, A = {a,b} ∧ G.graph.Adj a b ∧
      G.deg a = 5 ∧ G.deg b = 5 ∧ G.trianglesOn a b = 3 := by
  classical
  obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp size
  have cnt := pairIncident (G := G) a b ne
  have da := degree_of_connected five a
  have db := degree_of_connected five b
  have lo := low
  unfold density at lo
  rw [size] at lo
  have adj : G.graph.Adj a b := by
    by_contra miss
    rw [if_neg miss] at cnt
    omega
  rw [if_pos adj] at cnt
  have da' : G.deg a = 5 := by omega
  have db' : G.deg b = 5 := by omega
  refine ⟨by unfold density; rw [size]; omega,a,b,rfl,adj,da',db',?_⟩
  let N := G.neighbours a
  let M := G.neighbours b
  have union_eq : N ∪ M = {a,b} ∪ G.boundary {a,b} := by
    ext w
    simp only [N,M,Finset.mem_union,mem_neighbours,Finset.mem_insert,Finset.mem_singleton,
      mem_vertexBoundary,not_or]
    rcases eq_or_ne w a with rfl|wa
    · simp [adj.symm]
    rcases eq_or_ne w b with rfl|wb
    · simp [adj]
    simp [wa,wb]
  have dis : Disjoint ({a,b} : Finset _) (G.boundary {a,b}) :=
    Finset.disjoint_left.mpr (fun _ h q => ((mem_vertexBoundary _ _ _).mp q).1 h)
  have total := Finset.card_union_add_card_inter N M
  rw [union_eq,Finset.card_union_of_disjoint dis,size,bd] at total
  have n : N.card = 5 := (card_neighbours _ _).trans da'
  have m : M.card = 5 := (card_neighbours _ _).trans db'
  have eq : Finset.univ.filter (fun w => G.graph.Adj a w ∧ G.graph.Adj b w) = N ∩ M := by
    ext w; simp [N,M,mem_neighbours]
  change (Finset.univ.filter (fun w => G.graph.Adj a w ∧ G.graph.Adj b w)).card = _
  rw [eq]; omega

end C21.Graph.FiveConn
