module

public import GraphMinor.GM05.SeriesParallelDefs
import GraphMinor.GM05.ForestDecomposition

/-! Width transfer for the series reductions used to preserve the ends of
off-cycle edges in annular linkage minimisation. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set SimpleGraph GraphMinor.GM05

variable {V : Type}

private theorem neighbour_bag_of_eliminate {I : Type} [Fintype I] [Finite V]
    {G : (⊤ : SimpleGraph V).Subgraph} {v : V} {T : SimpleGraph I} {χ : I → Set V}
    (h : IsTreeDecomposition (eliminateVertex G v) T χ)
    (hd : (G.neighborSet v).ncard ≤ 2) : ∃ t, G.neighborSet v ⊆ χ t := by
  classical
  have hmem : ∀ x ∈ G.neighborSet v, x ∈ (eliminateVertex G v).verts :=
    fun x hx => ⟨hx.snd_mem, hx.ne.symm⟩
  by_cases hs : (G.neighborSet v).ncard ≤ 1
  · by_cases hn : (G.neighborSet v).Nonempty
    · obtain ⟨x, hx⟩ := hn
      have hx' := hmem x hx
      rw [← h.iUnion_eq] at hx'
      obtain ⟨t, ht⟩ := mem_iUnion.mp hx'
      exact ⟨t, fun z hz => ((ncard_le_one (toFinite _)).mp hs z hz x hx).symm ▸ ht⟩
    · obtain ⟨t⟩ := h.isTree.connected.nonempty
      exact ⟨t, fun z hz => (hn ⟨z, hz⟩).elim⟩
  · obtain ⟨x, y, hxy, he⟩ := ncard_eq_two.mp (show (G.neighborSet v).ncard = 2 by omega)
    have hx : x ∈ G.neighborSet v := he ▸ mem_insert x {y}
    have hy : y ∈ G.neighborSet v := he ▸ mem_insert_of_mem x (mem_singleton y)
    obtain ⟨t, hxt, hyt⟩ := h.adj_mem ⟨hxy, hmem x hx, hmem y hy, Or.inr ⟨hx, hy⟩⟩
    refine ⟨t, ?_⟩
    rw [he]
    intro z hz
    rcases hz with rfl | rfl
    · exact hxt
    · exact hyt

/-- Reversing a single series reduction adds one bag of size at most three. -/
theorem treeWidthLE_restore_degree_two [Finite V] {G : (⊤ : SimpleGraph V).Subgraph}
    {v : V} (hv : v ∈ G.verts) (hd : (G.neighborSet v).ncard ≤ 2) {w : ℕ}
    (h : TreeWidthLE (eliminateVertex G v) w) : TreeWidthLE G (max 2 w) := by
  obtain ⟨I, hI, T, χ, htd, hwidth⟩ := h
  let _ : Fintype I := hI
  obtain ⟨t, ht⟩ := neighbour_bag_of_eliminate htd hd
  have hdel : IsTreeDecomposition (G.deleteVerts {v}) T χ := by
    refine ⟨htd.isTree, htd.iUnion_eq, ?_, htd.inter_subset⟩
    rintro x y ⟨hx, hy, hxy⟩
    exact htd.adj_mem ⟨hxy.ne, hx, hy, Or.inl hxy⟩
  apply treeWidthLE_of_isTreeDecomposition
    (attach_vertex_decomposition hv hdel t (G.neighborSet v) ht (fun _ hx => hx))
  intro t
  cases t with
  | none => exact (ncard_insert_le v _).trans (Nat.add_le_add_right (hd.trans (le_max_left _ _)) 1)
  | some t => exact (hwidth t).trans (Nat.add_le_add_right (le_max_right _ _) 1)

private theorem neighbour_card_eliminate_le [Finite V] {G : (⊤ : SimpleGraph V).Subgraph}
    {v x : V} (hd : (G.neighborSet v).ncard ≤ 2) :
    ((eliminateVertex G v).neighborSet x).ncard ≤ (G.neighborSet x).ncard := by
  classical
  by_cases hvx : G.Adj v x
  · let f (y : V) := if G.Adj x y then y else v
    let S := (eliminateVertex G v).neighborSet x
    have hS : f '' S ⊆ G.neighborSet x := by
      rintro _ ⟨y, hy, rfl⟩
      by_cases h : G.Adj x y
      · simp [f, h]
      · simpa [f, h] using hvx.symm
    have hf : InjOn f S := by
      intro y hy z hz he
      by_cases hy' : G.Adj x y <;> by_cases hz' : G.Adj x z
      · simpa [f, hy', hz'] using he
      · have eq : y = v := by simpa [f, hy', hz'] using he
        exact (hy.2.2.1.2 eq).elim
      · have eq : v = z := by simpa [f, hy', hz'] using he
        exact (hz.2.2.1.2 eq.symm).elim
      · by_contra hyz
        have hxy : x ≠ y := hy.1
        have hxz : x ≠ z := hz.1
        have hY := (hy.2.2.2.resolve_left hy').2
        have hZ := (hz.2.2.2.resolve_left hz').2
        have h₂ : insert x ({y, z} : Set V) ⊆ G.neighborSet v := by
          intro s hs
          simp only [mem_insert_iff, mem_singleton_iff] at hs
          rcases hs with rfl | rfl | rfl
          · exact hvx
          · exact hY
          · exact hZ
        have hcard : (insert x ({y, z} : Set V)).ncard = 3 := by
          rw [ncard_insert_of_notMem, ncard_pair hyz]
          simp [hxy, hxz]
        have hcon := ncard_le_ncard h₂
        omega
    rw [← Set.InjOn.ncard_image hf]
    exact ncard_le_ncard hS
  · exact ncard_le_ncard (fun _ hy => hy.2.2.2.resolve_right (fun h => hvx h.1))

/-- Eliminating all degree-at-most-two vertices outside the prescribed anchor
set yields a graph on the anchors, with decompositions that lift at width
at most two or their original width, whichever is larger. -/
theorem exists_degree_two_elimination [Finite V] (G : (⊤ : SimpleGraph V).Subgraph)
    (A : Set V) (hA : A ⊆ G.verts)
    (hdeg : ∀ v ∈ G.verts \ A, (G.neighborSet v).ncard ≤ 2) :
    ∃ L : List V, ((L.foldl eliminateVertex G).verts = A) ∧
      ∀ w, TreeWidthLE (L.foldl eliminateVertex G) w → TreeWidthLE G (max 2 w) := by
  classical
  let ok (n : ℕ) := ∀ H : (⊤ : SimpleGraph V).Subgraph, H.verts.ncard = n →
    A ⊆ H.verts → (∀ v ∈ H.verts \ A, (H.neighborSet v).ncard ≤ 2) →
    ∃ L : List V, ((L.foldl eliminateVertex H).verts = A) ∧
      ∀ w, TreeWidthLE (L.foldl eliminateVertex H) w → TreeWidthLE H (max 2 w)
  have prove : ∀ n, ok n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H hn hAh hdh
      by_cases he : H.verts = A
      · refine ⟨[], he, ?_⟩
        rintro w ⟨I, hI, T, χ, hT, hw⟩
        exact ⟨I, hI, T, χ, hT, fun t => (hw t).trans
          (Nat.add_le_add_right (le_max_right _ _) 1)⟩
      have hs : ¬ H.verts ⊆ A := fun hs => he (hs.antisymm hAh)
      obtain ⟨v, hv, hnA⟩ := not_subset.mp hs
      let J := eliminateVertex H v
      have hlt : J.verts.ncard < n := by
        rw [← hn]
        exact ncard_sdiff_singleton_lt_of_mem hv (toFinite _)
      have hAJ : A ⊆ J.verts := fun x hx => ⟨hAh hx, fun heq => hnA (heq ▸ hx)⟩
      have hdv := hdh v ⟨hv, hnA⟩
      have hdJ : ∀ x ∈ J.verts \ A, (J.neighborSet x).ncard ≤ 2 := fun x hx =>
        (neighbour_card_eliminate_le hdv).trans (hdh x ⟨hx.1.1, hx.2⟩)
      obtain ⟨L, hL, hw⟩ := ih J.verts.ncard hlt J rfl hAJ hdJ
      refine ⟨v :: L, hL, fun w h => ?_⟩
      have hr := treeWidthLE_restore_degree_two hv hdv (hw w h)
      rwa [← max_assoc, max_self] at hr
  exact prove _ G rfl hA hdeg

end Paper2.ExtLinkages
