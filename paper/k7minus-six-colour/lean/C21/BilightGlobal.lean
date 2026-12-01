import C21.SmallCuts
import C21.DegreeFiveCycle
import C21.ExactDensity
import C21.LowSide

namespace C21.Graph.BilightGlobal

open RootedSeparation FragmentEnd

variable {G : Graph}

/-- In a five-connected minimum counterexample at the sharp threshold,
minimum degree six on the shore already rules out orders one through three.
In the equality case on the closed shore a single extra root edge suffices. -/
theorem large_of_degree (targets : RootedTargets) (helpers : RootedHelpers)
    (minimal : MinBad 7 G) (five : KConnected 5 G) (A : Finset (Fin G.n))
    (frag : ProperFiveFragment G A) (degree : ∀ v ∈ A, 6 ≤ G.deg v) : 4 ≤ A.card := by
  classical
  by_contra small
  have pos := Finset.card_pos.mpr frag.1
  have two : 2 ≤ A.card := by
    by_contra little
    obtain ⟨v,eq⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
    have deg := degree v (eq ▸ Finset.mem_singleton_self v)
    have bd : G.boundary {v} = G.graph.neighborFinset v := by
      ext w
      rw [mem_vertexBoundary]
      simp [SimpleGraph.mem_neighborFinset,and_iff_right_of_imp (fun h : G.graph.Adj v w => h.ne.symm)]
    have h := frag.2.1
    rw [eq,bd] at h
    change 6 ≤ (G.graph.neighborFinset v).card at deg
    omega
  have heavy := LowSide.small_heavy A degree (by omega)
  obtain ⟨P,pa,_,proper⟩ := SixConnectivity.realize A frag
  let B := P.openSide true
  let S := rootSet P.roots
  have dense := minimal.1.2.2.1
  obtain ⟨b,_,low,_⟩ := orientation_of_five_connected P targets helpers minimal.1.2.2.2
    (by unfold globalDensity; omega) five proper
  have lowB : density G B ≤ 1 := by
    cases b with
    | false => exact low
    | true => simp only [Bool.not_true,pa] at low; omega
  have nclosed : Bᶜ.card = A.card + 5 := by
    have order : (P.openSide false).card + B.card + 5 = G.n := vertex_count P false
    rw [pa] at order
    have split := Finset.card_compl_add_card B
    rw [Fintype.card_fin] at split
    omega
  have count := restriction_count B
  have almost : 4 * Bᶜ.card ≤ (restriction G Bᶜ).edges + 8 := by
    have split := Finset.card_compl_add_card B
    rw [Fintype.card_fin] at split
    unfold density at lowB
    omega
  have absent := minimal.1.2.2.2
  have noDense (J : Graph) (order : J.n = Bᶜ.card) (minor : J.Minor G)
      (bound : 4 * Bᶜ.card ≤ J.edges + 7) : False :=
    absent ((SmallOrder.denseSmall J (by omega) (by omega) (by omega)).trans minor)
  by_cases pair : ∃ i j : Fin 5, i ≠ j ∧ ¬G.graph.Adj (P.roots i) (P.roots j)
  · obtain ⟨i,j,ij,miss⟩ := pair
    have sep : G.Separated B (P.openSide false) := opposite_separated P true
    obtain ⟨D,sub,_,bd,connected⟩ := fullComponent five sep (proper true) (proper false)
      (cutSide P true).boundary (le_of_eq (roots_card P.roots))
    have root (k : Fin 5) : P.roots k ∈ S := (mem_roots _ _).mpr ⟨_,rfl⟩
    have keep (k : Fin 5) : P.roots k ∈ Bᶜ :=
      Finset.mem_compl.mpr (fun h => Finset.disjoint_left.mp (cutSide P true).disjoint h (root k))
    obtain ⟨J,_,order,added,minor,_⟩ := fillMissingEdgeLabelled Bᶜ D
      (Finset.disjoint_left.mpr (fun _ hd hb => Finset.mem_compl.mp hb (sub hd)))
      connected (keep i) (keep j) (bd ▸ root i) (bd ▸ root j) (P.roots.injective.ne ij) miss
    exact noDense J order minor (by omega)
  · have eq : rootGraph G P.roots = ⊤ := by
      ext i j
      change G.graph.Adj (P.roots i) (P.roots j) ↔ i ≠ j
      exact ⟨fun e h => e.ne (congrArg P.roots h), fun h => by_contra fun ne => pair ⟨i,j,h,ne⟩⟩
    have roots : edgeCount (rootGraph G P.roots) = 10 := by
      rw [eq,edgeCount,Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card]
      decide
    have counts := edge_count P false
    rw [pa,roots] at counts
    change G.incident A + G.incident B + 10 = G.edges at counts
    unfold density at heavy
    exact noDense (restriction G Bᶜ) rfl (restriction_minor Bᶜ) (by omega)

section
variable (targets : RootedTargets) (helpers : RootedHelpers)
  (extract : DNR_Extraction) (reduction : DNR_Reduction)

include targets helpers extract reduction

theorem noHeavy (G : Graph) (minimal : MinBad 7 G) : SixConnectivity.NoSeparatedHeavy G :=
  HeavyLinkage.noHeavy targets helpers extract reduction G minimal

theorem exact_edges (G : Graph) (minimal : MinBad 7 G) : 4 * G.n = G.edges + 7 :=
  exact_edges_of_five minimal (five targets helpers extract reduction minimal)
    (noHeavy targets helpers extract reduction G minimal) targets helpers

theorem min_deg_six (G : Graph) (minimal : MinBad 7 G) : ∀ v, 6 ≤ G.deg v :=
  DegreeFive.minDegreeSix minimal (five targets helpers extract reduction minimal)
    (noHeavy targets helpers extract reduction G minimal)

theorem large (G : Graph) (minimal : MinBad 7 G) (A : Finset (Fin G.n))
    (frag : ProperFiveFragment G A) : 4 ≤ A.card :=
  large_of_degree targets helpers minimal (five targets helpers extract reduction minimal) A frag
    (fun v _ => min_deg_six targets helpers extract reduction G minimal v)

theorem low (G : Graph) (minimal : MinBad 7 G) : SixConnectivity.LowSideEdge G :=
  LowSide.lowSideEdge G minimal targets (five targets helpers extract reduction minimal)
    (min_deg_six targets helpers extract reduction G minimal)

/-- The six-connectivity hypothesis in the sharp extremal argument,
derived from the labelled rooted theorems and the DNR fragment rules. -/
theorem structureAt_seven : StructureAt 7 := by
  intro G minimal
  exact SixConnectivity.minBad_six_connected G minimal
    (five targets helpers extract reduction minimal) targets helpers
    (large targets helpers extract reduction G minimal)
    (noHeavy targets helpers extract reduction G minimal)
    (low targets helpers extract reduction G minimal)

end

end C21.Graph.BilightGlobal
