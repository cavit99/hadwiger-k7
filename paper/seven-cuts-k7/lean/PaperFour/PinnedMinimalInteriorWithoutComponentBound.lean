import PaperFour.BoundaryCut
import PaperFour.SideComponent
import PaperFour.ExcludeTwoVertexCutComponent
import PaperFour.SevenNeighbourhoodSingletonRigidity

namespace PaperFour.PinnedMinimalInteriorWithoutComponentBound
open C21 C21.Graph Finset
open scoped Classical
private theorem pinned_mem_neighbours (G : Graph) (v x : Fin G.n) :
    x ∈ G.neighbours v ↔ G.graph.Adj v x := by
  classical
  first
  | exact G.mem_neighbours
  | exact G.mem_neighbours v x
  | simp [C21.Graph.neighbours] <;> done
  | simp [C21.Graph.neighbours, SimpleGraph.adj_comm] <;> done
  | simp [C21.Graph.neighbours, C21.Graph.graph, SimpleGraph.adj_comm] <;> done
  | exact?

private theorem pinned_mem_boundary (G : Graph) (S : Finset (Fin G.n)) (x : Fin G.n) :
    x ∈ G.boundary S ↔ x ∉ S ∧ ∃ y ∈ S, G.graph.Adj y x := by
  classical
  first
  | exact G.mem_boundary
  | exact G.mem_boundary S x
  | simp [C21.Graph.boundary, pinned_mem_neighbours, and_comm,
      SimpleGraph.adj_comm] <;> done
  | simp [C21.Graph.boundary, pinned_mem_neighbours, Finset.mem_biUnion,
      Finset.Nonempty, and_comm, SimpleGraph.adj_comm] <;> aesop <;> done
  | simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph,
      and_comm, SimpleGraph.adj_comm] <;> aesop <;> done
  | exact?

private theorem pinned_eq_singleton {V : Type*} [DecidableEq V] {S : Finset V} {a : V}
    (ha : a ∈ S) (hs : S.card ≤ 1) : S = {a} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    have he : x = a := Finset.mem_singleton.mp hx
    simpa only [he] using ha
  · simpa only [Finset.card_singleton] using hs

theorem pinned_minimal_interior_without_component_bound : ∀ (G : Graph) (A B W : Finset (Fin G.n)), SevenColour.CriticalAt 6 G → KConnected 7 G → G.Separated A B → B.Nonempty → 2 ≤ A.card → (G.boundary A).card = 7 → W ⊆ G.boundary A → ∃ E : Finset (Fin G.n), E ⊆ A ∧ 3 ≤ E.card ∧ (G.boundary E).card = 7 ∧ W ⊆ G.boundary E ∧ (∀ x ∈ E, ∀ y ∈ E, Within G.graph (fun z => z ∈ E) x y) ∧ (∀ Y ⊆ E, Y.Nonempty → 7 ≤ (G.boundary Y).card) ∧ (∀ Y ⊂ E, 2 ≤ Y.card → W ⊆ G.boundary Y → 7 < (G.boundary Y).card) ∧ (∀ t ∈ G.boundary E \ W, 2 ≤ (E ∩ G.neighbours t).card) := by
  classical
  intro G A B W hcrit hk hsep hB hA hbd hW
  have lower : ∀ Y ⊆ A, Y.Nonempty → 7 ≤ (G.boundary Y).card := by
    intro Y hYA hY
    by_contra hn
    have hle : (G.boundary Y).card ≤ 7 := by omega
    have he := (BoundaryCut.boundary_cut G A B Y hk hsep hB hYA hY hle).1
    omega
  let F := A.powerset.filter
    (fun Y => 2 ≤ Y.card ∧ (G.boundary Y).card = 7 ∧ W ⊆ G.boundary Y)
  have hmem (Y : Finset (Fin G.n)) :
      Y ∈ F ↔ Y ⊆ A ∧ 2 ≤ Y.card ∧ (G.boundary Y).card = 7 ∧ W ⊆ G.boundary Y := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
  have hF : F.Nonempty :=
    ⟨A, (hmem A).2 ⟨by intro x hx; exact hx, hA, hbd, hW⟩⟩
  obtain ⟨E, hEF, hmin⟩ := Finset.exists_min_image F (fun Y => Y.card) hF
  obtain ⟨hEA, hE2, hEbd, hEW⟩ := (hmem E).1 hEF
  have hEN : E.Nonempty := Finset.card_pos.mp (by omega)
  have force (Y : Finset (Fin G.n)) (hYE : Y ⊆ E) (hY2 : 2 ≤ Y.card)
      (hle : (G.boundary Y).card ≤ 7) (hWY : W ⊆ G.boundary Y) : Y = E := by
    have hYA : Y ⊆ A := hYE.trans hEA
    have hlo := lower Y hYA (Finset.card_pos.mp (by omega))
    have he : (G.boundary Y).card = 7 := by omega
    exact Finset.eq_of_subset_of_card_le hYE (hmin Y ((hmem Y).2 ⟨hYA, hY2, he, hWY⟩))
  let T := G.boundary E
  have hT : T.card = 7 := hEbd
  have hWT : W ⊆ T := hEW
  have hout (x : Fin G.n) (hx : x ∈ E) : x ∉ T := by
    intro ht
    exact ((pinned_mem_boundary G E x).1 ht).1 hx
  let comp (a : Fin G.n) : Finset (Fin G.n) :=
    Finset.univ.filter (fun x => Within G.graph (fun z => z ∉ T) a x)
  have hc (a x : Fin G.n) : x ∈ comp a ↔ Within G.graph (fun z => z ∉ T) a x := by
    simp [comp]
  have hself (a : Fin G.n) (ha : a ∈ E) : a ∈ comp a :=
    (hc a a).2 (.refl (hout a ha))
  have hcompSub (a : Fin G.n) (ha : a ∈ E) : comp a ⊆ E := by
    intro x hx
    exact SideComponent.boundary_within_mem G (T := T) (by intro z hz; exact hz)
      ha ((hc a x).1 hx)
  have hcompEq (a : Fin G.n) (ha : a ∈ E) : G.boundary (comp a) = T := by
    have hs : G.boundary (comp a) ⊆ T := by
      intro x hx
      obtain ⟨hxc, y, hy, hyx⟩ := (pinned_mem_boundary G (comp a) x).1 hx
      by_contra hxt
      exact hxc ((hc a x).2 (.step ((hc a y).1 hy) hyx hxt))
    have hlo := lower (comp a) ((hcompSub a ha).trans hEA) ⟨a, hself a ha⟩
    exact Finset.eq_of_subset_of_card_le hs (by omega)
  have hfull (a : Fin G.n) (ha : a ∈ E) (hlarge : 2 ≤ (comp a).card) : comp a = E :=
    force (comp a) (hcompSub a ha) hlarge
      (by simpa only [hcompEq a ha] using hT.le)
      (by simpa only [hcompEq a ha] using hWT)
  have hsingle (a : Fin G.n) (ha : a ∈ E) (hsmall : ¬ 2 ≤ (comp a).card) :
      G.neighbours a = T := by
    have hs := pinned_eq_singleton (hself a ha) (by omega)
    have he : G.boundary (comp a) = G.neighbours a := by
      rw [hs]
      ext x
      rw [pinned_mem_boundary, pinned_mem_neighbours]
      constructor
      · rintro ⟨_, y, hy, hyx⟩
        have hya : y = a := Finset.mem_singleton.mp hy
        simpa only [hya] using hyx
      · intro hax
        refine ⟨?_, a, Finset.mem_singleton.mpr rfl, hax⟩
        intro hx
        have hxa : x = a := Finset.mem_singleton.mp hx
        have haa : G.graph.Adj a a := by simpa only [hxa] using hax
        first
        | exact G.graph.loopless a haa
        | exact hax.ne hxa.symm
        | simpa using haa
    exact he.symm.trans (hcompEq a ha)
  have hconnected : ∀ x ∈ E, ∀ y ∈ E, Within G.graph (fun z => z ∈ E) x y := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst y
      exact .refl hx
    by_cases hlargeX : 2 ≤ (comp x).card
    · have he := hfull x hx hlargeX
      exact SideComponent.side_connected G T E x
        (fun z => by rw [← he]; exact hc x z) hx hy
    by_cases hlargeY : 2 ≤ (comp y).card
    · have he := hfull y hy hlargeY
      exact SideComponent.side_connected G T E y
        (fun z => by rw [← he]; exact hc y z) hx hy
    have hrig := (SevenNeighbourhoodSingletonRigidity.seven_neighbourhood_singleton_rigidity
      G T x hcrit hT (hsingle x hx hlargeX)).1
    exact (hxy (hrig y (hsingle y hy hlargeY)).symm).elim
  have hE3 : 3 ≤ E.card := by
    by_contra hn
    obtain ⟨u, hu⟩ := hEN
    have he : (E.erase u).card = 1 := by
      rw [Finset.card_erase_of_mem hu]
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (E.erase u).card by omega)
    obtain ⟨hvu, hvE⟩ := Finset.mem_erase.mp hv
    have hs := pinned_eq_singleton hv he.le
    have hpair (x : Fin G.n) : x ∈ E ↔ x = u ∨ x = v := by
      constructor
      · intro hx
        by_cases hxu : x = u
        · exact Or.inl hxu
        · have hm : x ∈ E.erase u := Finset.mem_erase.mpr ⟨hxu, hx⟩
          rw [hs] at hm
          exact Or.inr (Finset.mem_singleton.mp hm)
      · rintro (hxu | hxv)
        · simpa only [hxu] using hu
        · simpa only [hxv] using hvE
    have hcut : Cut G T :=
      (BoundaryCut.boundary_cut G A B E hk hsep hB hEA ⟨u, hu⟩ hEbd.le).2.1
    refine ExcludeTwoVertexCutComponent.exclude_two_vertex_cut_component G T u v
      hcrit hk hT hcut (Ne.symm hvu) (hout u hu) (hout v hvE) ?_
    intro x
    rw [← hpair x]
    constructor
    · intro p
      exact SideComponent.boundary_within_mem G (T := T) (by intro z hz; exact hz) hu p
    · intro hx
      exact (hconnected u hu x hx).mono (fun z hz => hout z hz)
  refine ⟨E, hEA, hE3, hEbd, hEW, hconnected, ?_, ?_, ?_⟩
  · intro Y hYE hY
    exact lower Y (hYE.trans hEA) hY
  · intro Y hYE hY2 hWY
    have hs : Y ⊆ E := by
      first
      | exact hYE.1
      | exact le_of_lt hYE
      | exact (Finset.ssubset_iff_subset_ne.mp hYE).1
    by_contra hn
    have he := force Y hs hY2 (by omega) hWY
    have hlt := Finset.card_lt_card hYE
    rw [he] at hlt
    exact (Nat.lt_irrefl _) hlt
  · intro t ht
    obtain ⟨htT, htW⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨_, u, hu, hut⟩ := (pinned_mem_boundary G E t).1 htT
    have huN : u ∈ E ∩ G.neighbours t :=
      Finset.mem_inter.mpr ⟨hu, (pinned_mem_neighbours G t u).2 hut.symm⟩
    by_contra hn
    have huniq := pinned_eq_singleton huN (by omega)
    let Y := E.erase u
    have hYE : Y ⊆ E := by
      intro x hx
      exact (Finset.mem_erase.mp hx).2
    have hY2 : 2 ≤ Y.card := by
      change 2 ≤ (E.erase u).card
      rw [Finset.card_erase_of_mem hu]
      omega
    have hsub : G.boundary Y ⊆ insert u (T.erase t) := by
      intro x hx
      obtain ⟨hxY, v, hvY, hvx⟩ := (pinned_mem_boundary G Y x).1 hx
      by_cases hxu : x = u
      · exact Finset.mem_insert.mpr (Or.inl hxu)
      have hxE : x ∉ E := fun hm => hxY (Finset.mem_erase.mpr ⟨hxu, hm⟩)
      have hxt : x ≠ t := by
        intro he
        have htv : G.graph.Adj t v := by simpa only [he] using hvx.symm
        have hm : v ∈ E ∩ G.neighbours t :=
          Finset.mem_inter.mpr ⟨hYE hvY, (pinned_mem_neighbours G t v).2 htv⟩
        rw [huniq] at hm
        exact (Finset.mem_erase.mp hvY).1 (Finset.mem_singleton.mp hm)
      have hxT : x ∈ T := (pinned_mem_boundary G E x).2 ⟨hxE, v, hYE hvY, hvx⟩
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hxt, hxT⟩))
    have huR : u ∉ T.erase t := fun hm => hout u hu (Finset.mem_erase.mp hm).2
    have hR : (insert u (T.erase t)).card = 7 := by
      first
      | rw [Finset.card_insert_of_notMem huR, Finset.card_erase_of_mem htT, hT]
      | rw [Finset.card_insert_of_not_mem huR, Finset.card_erase_of_mem htT, hT]
    have hlo := lower Y (hYE.trans hEA) (Finset.card_pos.mp (by omega))
    have hbY : G.boundary Y = insert u (T.erase t) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hWY : W ⊆ G.boundary Y := by
      rw [hbY]
      intro x hx
      exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_erase.mpr ⟨fun he => htW (he ▸ hx), hWT hx⟩))
    have hle : (G.boundary Y).card ≤ 7 := by
      simpa only [hbY, hR] using (Nat.le_refl 7)
    have he := force Y hYE hY2 hle hWY
    have hm : u ∈ Y := by rwa [he]
    exact (Finset.mem_erase.mp hm).1 rfl

end PaperFour.PinnedMinimalInteriorWithoutComponentBound

#print axioms PaperFour.PinnedMinimalInteriorWithoutComponentBound.pinned_minimal_interior_without_component_bound
