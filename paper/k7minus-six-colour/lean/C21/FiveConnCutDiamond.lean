import C21.FiveConnBase

/-! The opposite rooted clique for the four-vertex diamond in Section 7. -/

namespace C21.Graph.FiveConn

open RootedSeparation FragmentEnd BilightGlobal

variable {G : Graph}

/-- A four-vertex set with at most fifteen incident edges and at most five
external neighbours has a nonempty opposite shore in a minimum counterexample.
That opposite shore contains a clique model rooted at the five neighbours. -/
theorem diamondOppositeClique (h : Minimal G) (targets : RootedTargets)
    (D : Finset (Fin G.n)) (size : D.card = 4) (incident : G.incident D ≤ 15)
    (boundary : (G.boundary D).card ≤ 5) :
    ∃ P : FiveCut G, P.openSide false = D ∧ rootSet P.roots = G.boundary D ∧
      Nonempty (RootedModel (⊤ : SimpleGraph (Fin 5)) G P.roots (P.openSide true) id) := by
  classical
  have order := FiveConn.order h
  have dense := h.dense
  have outside : ∃ w, w ∉ D ∧ w ∉ G.boundary D := by
    by_contra no
    have sub : Dᶜ ⊆ G.boundary D := by
      intro w hw
      by_contra miss
      exact no ⟨w,Finset.mem_compl.mp hw,miss⟩
    have high := (Finset.card_le_card sub).trans boundary
    have count := Finset.card_compl_add_card D
    rw [Fintype.card_fin,size] at count
    have five : Dᶜ.card = 5 := by omega
    let J := restriction G Dᶜ
    have cap := J.graph.card_edgeFinset_le_card_choose_two
    change J.edges ≤ (Fintype.card (Fin J.n)).choose 2 at cap
    rw [Fintype.card_fin,show J.n = 5 from five] at cap
    have small : J.edges ≤ 10 := cap
    have del : J.edges + G.incident D = G.edges := restriction_count D
    omega
  obtain ⟨w,wd,wb⟩ := outside
  have sep : G.Separated D {w} := by
    refine ⟨Finset.disjoint_singleton_right.mpr wd,?_⟩
    intro a ha b hb e
    obtain rfl := Finset.mem_singleton.mp hb
    exact wb ((mem_vertexBoundary _ _ _).mpr ⟨wd,a,ha,e⟩)
  have dn : D.Nonempty := Finset.card_pos.mp (by omega)
  have required := h.five.2 D {w} dn (Finset.singleton_nonempty _) sep
  have frag : ProperFiveFragment G D := ⟨dn,by omega,{w},Finset.singleton_nonempty _,sep⟩
  obtain ⟨P,left,cut,proper⟩ := SixConnectivity.realize D frag
  have sum := density_sum P false
  change density G (P.openSide false) + density G (P.openSide true) = _ at sum
  rw [left] at sum
  have low : density G D ≤ -1 := by unfold density; omega
  have bound : (missing G P.roots : ℤ) + 3 ≤ 2 * density G (P.openSide true) := by
    unfold globalDensity at sum
    omega
  exact ⟨P,left,P.labels.symm.trans cut,rootedClique targets P.roots _ (cutSide P true)
    (cut_light_of_five_connected P h.five true (proper false)) bound⟩

end C21.Graph.FiveConn
