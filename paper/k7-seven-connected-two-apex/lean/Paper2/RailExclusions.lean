module

public import Paper2.SectionBlocks
public import Paper2.RailStationary
public import Paper2.HandoffStationary
public import Paper2.BranchBound
public import Paper2.BridgeNormalisation

@[expose] public section

namespace Paper2

open Set SimpleGraph

namespace RailDecomp

variable {V : Type} {G : SimpleGraph V} {q n : ℕ}

/-- The stationary vertices seen by a rail through bridges of a section. -/
def stationaryNeighbours (D : RailDecomp G q (n + 1)) (i : Fin n) (r : Fin q) : Set V :=
  {x | ∃ s, D.Stationary s ∧ D.contact 0 s = x ∧
    D.BridgeAdjacent (show i.castSucc ≤ i.succ from Nat.le_succ _) r s}

/-- The two adjoining moving slices below meet by a rail edge. The gap
between them is allocated to the left slice up to its last vertex, which
belongs to the right slice. -/
theorem extend_stationary_slice (D : RailDecomp G q (n + 1)) (hD : D.Homogeneous)
    {a b c : Fin (n + 1)} (hab : a ≤ b) (hbc : b < c) {r : Fin q} (hr : ¬ D.Stationary r)
    {A : Set V} (hconn : (G.induce A).Connected)
    (ha : A ⊆ D.cuts.slab a b) (hav : Disjoint A D.stationaryVertices)
    (hm : D.contact b r ∈ A) :
    ∃ B : Set V, A ⊆ B ∧ (G.induce B).Connected ∧
      B ⊆ D.cuts.slab a c ∧ Disjoint B D.stationaryVertices ∧
      Disjoint B (D.cuts.decomposition.portal c) ∧
      (∃ x ∈ B, G.Adj x (D.contact c r)) ∧
      B = A ∪ {x | x ∈ (D.route hbc.le r).dropLast.support} := by
  let p := D.route hbc.le r
  let P := {x | x ∈ p.dropLast.support}
  have hnil : ¬ p.Nil := fun he => neq_of_not_stationary hD hbc hr he.eq
  have hsplit := Walk.support_dropLast_concat hnil
  have hP : ∀ ⦃x⦄, x ∈ P → x ∈ p.support := by
    intro x hx
    rw [← hsplit, List.mem_append]
    exact Or.inl hx
  have hPend : D.contact c r ∉ P := by
    intro hx
    have hnd := (D.route_isPath hbc.le r).support_nodup
    change p.support.Nodup at hnd
    rw [← hsplit] at hnd
    exact (List.nodup_append'.1 hnd).2.2 hx (by simp)
  refine ⟨A ∪ P, subset_union_left, ?_, ?_, ?_, ?_,
    ⟨p.penultimate, Or.inr p.dropLast.end_mem_support, p.adj_penultimate hnil⟩, rfl⟩
  · exact SimpleGraph.induce_union_connected hconn.preconnected
      p.dropLast.connected_induce_support.preconnected
      ⟨D.contact b r, hm, p.dropLast.start_mem_support⟩
  · exact union_subset (ha.trans (D.cuts.slab_mono le_rfl hbc.le))
      (fun _ hx => D.cuts.slab_mono hab le_rfl (D.route_in_slab hbc.le r (hP hx)))
  · refine hav.union_left ((D.route_avoids_stationary hbc.le hr).mono_left ?_)
    intro z hz
    exact hP hz
  · apply Set.disjoint_left.2
    intro x hx hp
    rcases hx with hx | hx
    · have h := slabs_inter_disjoint_off_stationary hD (a := a) (d := c) hbc
      exact Set.disjoint_left.1 h ⟨ha hx, fun he => Set.disjoint_left.1 hav hx he⟩
        ⟨D.cuts.portal_subset_slab le_rfl le_rfl hp, fun he => Set.disjoint_left.1 hav hx he⟩
    · have he := D.contact_unique c r x (D.route_support hbc.le r (hP hx)) hp
      exact hPend (he ▸ hx)

/-- Before rerouting, each advancing rail sees at most four stationary
vertices. Recurrent bridges provide the twelve disjoint connected slices
used in the minor model, with the last two joined by a moving rail edge. -/
theorem stationaryNeighbours_ncard_le_four [Finite V] {D : RailDecomp G q (n + 1)}
    (hD : D.Homogeneous) (hn : 23 ≤ n) (hfree : ¬ HasK7Minor G)
    (i : Fin n) {r : Fin q} (hr : ¬ D.Stationary r) :
    (D.stationaryNeighbours i r).ncard ≤ 4 := by
  classical
  by_contra! h
  let S := D.stationaryNeighbours i r
  obtain ⟨A, hA, hcA⟩ := Set.exists_subset_card_eq (s := S) (n := 5) h
  let _ := Fintype.ofFinite ↥A
  let e : ↥A ≃ Fin 5 := Fintype.equivFinOfCardEq (by rw [Set.fintypeCard_eq_ncard, hcA])
  let root : Fin 5 ↪ V := e.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hroot (j : Fin 5) : root j ∈ D.stationaryVertices := by
    obtain ⟨s, hs, he, _⟩ := hA (e.symm j).2
    exact ⟨s, hs, he⟩
  let index (j : Fin 12) : Fin n := ⟨2 * j.val, by have := j.isLt; omega⟩
  let a (j : Fin 12) := (index j).castSucc
  let b (j : Fin 12) := (index j).succ
  have hab (j : Fin 12) : a j ≤ b j := Nat.le_succ _
  have block_exists (j : Fin 12) :
      ∃ B : Set V, (G.induce B).Connected ∧ B ⊆ D.cuts.slab (a j) (b j) ∧
        {x | x ∈ (D.route (hab j) r).support} ⊆ B ∧ Disjoint B D.stationaryVertices ∧
        ∀ s ∈ A, ∃ x ∈ B, G.Adj s x := by
    let J : SimpleGraph (Fin 1) := ⊥
    have hJ : J.Connected := ⟨fun x y => Subsingleton.elim x y ▸ Reachable.rfl⟩
    obtain ⟨B, hconn, hB, hR, hNo, hsees⟩ :=
      D.exists_connected_sight_block (hab j) (fun _ => r) J hJ
        (fun {_ _} he => (show False from he).elim)
        (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, hs (a j)⟩)
        (fun _ => D.route_avoids_stationary (hab j) hr)
        (targets := A) (by
          intro x hx
          obtain ⟨s, hs, he, hAdj⟩ := hA hx
          exact ⟨0, s, (hs (a j)).trans he, (hs (b j)).trans he,
            (hD.bridgeAdjacent i (index j) r s).1 hAdj⟩)
    exact ⟨B, hconn, hB, hR 0, hNo, hsees⟩
  choose block hconn harea hrail havoid hsees using block_exists
  have gap : b 10 < a 11 := show (21 : ℕ) < 22 by decide
  obtain ⟨C, hsub, hC, hCarea, hCavoid, hCportal, ⟨x, hx, hadj⟩, _⟩ :=
    extend_stationary_slice D hD (hab 10) gap hr (hconn 10) (harea 10) (havoid 10)
      (hrail 10 (D.route (hab 10) r).end_mem_support)
  let slice (j : Fin 12) := if j = 10 then C else block j
  have contains (j : Fin 12) : block j ⊆ slice j := by
    by_cases he : j = 10
    · subst j
      simpa [slice] using hsub
    · simp [slice, he]
  have no_stationary (j : Fin 12) : Disjoint (slice j) D.stationaryVertices := by
    by_cases he : j = 10
    · subst j
      simpa [slice] using hCavoid
    · simpa [slice, he] using havoid j
  apply hfree (hasK7Minor_of_five_stationary_slices root slice ?_ ?_ ?_ ?_ ?_)
  · intro j
    by_cases he : j = 10
    · subst j
      simpa [slice] using hC
    · rw [show slice j = block j by simp [slice, he]]
      exact hconn j
  · have disj (j k : Fin 12) (hjk : j < k) : Disjoint (slice j) (slice k) := by
      by_cases ej : j = 10
      · subst j
        have ek : k = 11 := Fin.ext (by have := k.isLt; change 10 < k.val at hjk; omega)
        subst k
        simp only [slice, ite_eq_left rfl, ite_eq_right (show (11 : Fin 12) ≠ 10 by decide)]
        apply Set.disjoint_left.2
        intro v hv hy
        have hl := (hCarea hv).2
        have hr' := (harea 11 hy).1
        exact Set.disjoint_left.1 hCportal hv (D.cuts.decomposition_portal _ ▸ ⟨hl, hr'⟩)
      · let endCut := if k = 10 then a 11 else b k
        have hs : slice k ⊆ D.cuts.slab (a k) endCut := by
          by_cases ek : k = 10
          · subst k
            simpa [slice, endCut] using hCarea
          · simpa [slice, endCut, ek] using harea k
        have hg : b j < a k := show 2 * j.val + 1 < 2 * k.val by
          change j.val < k.val at hjk
          omega
        refine (slabs_inter_disjoint_off_stationary hD (a := a j) (d := endCut) hg).mono ?_ ?_
        · intro v hv
          exact ⟨harea j (by simpa [slice, ej] using hv),
            fun he => Set.disjoint_left.1 (no_stationary j) hv he⟩
        · intro v hv
          exact ⟨hs hv, fun he => Set.disjoint_left.1 (no_stationary k) hv he⟩
    intro j k hne
    exact (lt_or_gt_of_ne hne).elim (disj j k) (fun hjk => (disj k j hjk).symm)
  · intro j s he
    exact Set.disjoint_left.1 (no_stationary j) he (hroot s)
  · intro j s
    obtain ⟨v, hv, hvs⟩ := hsees j (root s) (e.symm s).2
    exact ⟨v, contains j hv, hvs⟩
  · exact ⟨x, by simpa [slice] using hx, D.contact (a 11) r,
      contains 11 (hrail 11 (D.route (hab 11) r).start_mem_support), hadj⟩

private theorem fine_slab_eq_bag (D : RailDecomp G q (n + 1)) (i : Fin n) :
    D.cuts.slab i.castSucc i.succ = D.cuts.decomposition.bag i.castSucc.succ := by
  change _ = D.cuts.leftAt i.succ.castSucc ∩ D.cuts.rightBefore i.castSucc.succ
  rw [D.cuts.leftAt_castSucc, D.cuts.rightBefore_succ, NestedVertexCuts.slab, inter_comm]

private theorem exists_component_on (G : SimpleGraph V) {W : Set V} {x : V} (hx : x ∈ W) :
    ∃ B : Set V, x ∈ B ∧ ComponentOn G W B := by
  let K := G.induce W
  let C := K.connectedComponentMk ⟨x, hx⟩
  let B := Subtype.val '' C.supp
  refine ⟨B, ⟨⟨x, hx⟩, rfl, rfl⟩, ?_⟩
  refine ⟨fun _ ⟨v, _, he⟩ => he ▸ v.2, ?_, ?_⟩
  · let f : C.toSimpleGraph →g G.induce B :=
      ⟨fun v => ⟨v.1.1, ⟨v.1, v.2, rfl⟩⟩, fun e => e⟩
    exact C.connected_toSimpleGraph.map f (fun ⟨v, w, hw, he⟩ =>
      ⟨⟨w, hw⟩, Subtype.ext he⟩)
  · rintro _ y ⟨v, hv, rfl⟩ hy he
    let w : W := ⟨y, hy⟩
    have eq := ConnectedComponent.sound (Adj.reachable (show K.Adj v w from he))
    exact ⟨w, eq.symm.trans hv, rfl⟩

private theorem ComponentOn.contained_in_slab (D : RailDecomp G q (n + 1))
    {W B : Set V} (hB : ComponentOn G W B) {a b : Fin (n + 1)}
    (hpa : Disjoint W (D.cuts.decomposition.portal a))
    (hpb : Disjoint W (D.cuts.decomposition.portal b))
    {x : V} (hx : x ∈ B) (ha : x ∈ D.cuts.slab a b) :
    B ⊆ D.cuts.slab a b := by
  intro y hy
  obtain ⟨p⟩ := hB.connected.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  let can_walk (v : B) := v.val ∈ D.cuts.slab a b
  have next {u v : B} (hu : can_walk u) (e : (G.induce B).Adj u v) : can_walk v :=
    D.cuts.slab_contains_neighbour hu
      (fun hp => Set.disjoint_left.1 hpa (hB.subset u.2) hp)
      (fun hp => Set.disjoint_left.1 hpb (hB.subset u.2) hp) e
  have stays {u v : B} (p : (G.induce B).Walk u v) (hu : can_walk u) : can_walk v := by
    induction p with
    | nil => exact hu
    | cons e _ ih => exact ih (next hu e)
  exact stays p ha

private theorem outside_neighbours_ncard [Finite V] (hG : IsSevenConnected G)
    {B N : Set V} (hB : B.Nonempty) (hnon : ((B ∪ N)ᶜ).Nonempty)
    (hno : Disjoint B N)
    (hneigh : ∀ x ∈ B, ∀ y, G.Adj x y → y ∈ B ∪ N) :
    7 ≤ N.ncard := by
  have hsep := hG.2 B (B ∪ N)ᶜ hB hnon
    (Set.disjoint_left.2 (fun _ hx hy => hy (Or.inl hx)))
    (fun x hx y hy e => hy (hneigh x hx y e))
  have hEq : (B ∪ (B ∪ N)ᶜ)ᶜ = N := by
    ext x
    classical
    by_cases hx : x ∈ B
    · have hnx : x ∉ N := fun h => Set.disjoint_left.1 hno hx h
      simp [hx, hnx]
    · simp [hx]
  rwa [hEq] at hsep

/-- If all rails stay fixed, the interiors of the fine sections provide
separate connected bags against their common portal. The repeated
six-contact minor bounds their number. -/
theorem section_count_le_of_all_stationary [Finite V] (D : RailDecomp G q (n + 1))
    (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (hn : 2 ≤ n)
    (hstat : ∀ r, D.Stationary r) : n ≤ 5 * q.choose 6 := by
  classical
  let W := D.stationaryVertices
  let _ := Fintype.ofFinite ↥W
  have hW (j : Fin (n + 1)) : D.cuts.decomposition.portal j = W := by
    refine subset_antisymm ?_ (D.stationaryVertices_in_portal j)
    intro x hx
    obtain ⟨r, hr⟩ := D.covers_portal j x hx
    exact ⟨r, hstat r, (hstat r j).symm.trans hr⟩
  have Wcard : W.ncard = q := hW 0 ▸ D.portal_ncard 0
  have outside_exists (i : Fin n) : ∃ x ∈ D.cuts.slab i.castSucc i.succ, x ∉ W := by
    have h := (D.proper i.castSucc).2
    rw [hW i.castSucc, ← fine_slab_eq_bag D i] at h
    exact Set.not_subset.1 h.not_ge
  have blocks (i : Fin n) : ∃ B : Set V, B.Nonempty ∧
      ComponentOn G Wᶜ B ∧ B ⊆ D.cuts.slab i.castSucc i.succ := by
    obtain ⟨x, hx, hxn⟩ := outside_exists i
    obtain ⟨B, hBx, hB⟩ := exists_component_on G (W := Wᶜ) hxn
    refine ⟨B, ⟨x, hBx⟩, hB, ?_⟩
    have hpa : Disjoint Wᶜ (D.cuts.decomposition.portal i.castSucc) := by rw [hW]; exact disjoint_compl_left
    have hpb : Disjoint Wᶜ (D.cuts.decomposition.portal i.succ) := by rw [hW]; exact disjoint_compl_left
    exact ComponentOn.contained_in_slab D hB hpa hpb hBx hx
  choose bags hnon hB harea using blocks
  have hdisj : Pairwise (fun i j => Disjoint (bags i) (bags j)) := by
    have aux (i j : Fin n) (hij : i < j) : Disjoint (bags i) (bags j) := by
      apply Set.disjoint_left.2
      intro x hx hy
      have hp : x ∈ D.cuts.decomposition.portal i.succ := by
        rw [D.cuts.decomposition_portal]
        exact ⟨(harea i hx).2, D.cuts.right_anti (show i.succ ≤ j.castSucc from hij) (harea j hy).1⟩
      exact hB i |>.subset hx (hW _ ▸ hp)
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim (aux i j) (fun h => (aux j i h).symm)
  let N (i : Fin n) := W ∩ railNeighbours G (bags i)
  have hN (i : Fin n) : 7 ≤ (N i).ncard := by
    let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨x, hx⟩ := hnon j
    apply outside_neighbours_ncard hconn (hnon i)
      ⟨x, fun he => he.elim (fun h => Set.disjoint_left.1 (hdisj hj) hx h)
        (fun h => (hB j).subset hx h.1)⟩
    · exact Set.disjoint_left.2 (fun _ hx hy => (hB i).subset hx hy.1)
    · intro x hx y e
      by_cases hy : y ∈ W
      · exact Or.inr ⟨hy, x, hx, e⟩
      · exact Or.inl ((hB i).closed hx hy e)
  have marks (i : Fin n) : ∃ S : Finset V, S ⊆ W.toFinset ∧ S.card = 6 ∧
      ∀ x ∈ S, ∃ y ∈ bags i, G.Adj x y := by
    obtain ⟨U, hU, hc⟩ := Set.exists_subset_card_eq (n := 6)
      (s := N i) ((by decide : 6 ≤ 7).trans (hN i))
    let _ := Fintype.ofFinite ↥U
    exact ⟨U.toFinset, fun x hx => Set.mem_toFinset.2 (hU (Set.mem_toFinset.1 hx)).1,
      (Set.ncard_eq_toFinset_card _).symm.trans hc, fun x hx => by
        obtain ⟨y, hy, e⟩ := (hU (Set.mem_toFinset.1 hx)).2
        exact ⟨y, hy, e.symm⟩⟩
  choose S hsub hsize hadj using marks
  have hb := branch_bound hfree W.toFinset bags (fun i => (hB i).connected) hdisj
    (fun i => Set.disjoint_left.2 (fun x hx hy => (hB i).subset hy (by simpa using hx)))
    S hsub hsize hadj
  simpa [← Set.ncard_eq_toFinset_card, Wcard] using hb

end RailDecomp

end Paper2
