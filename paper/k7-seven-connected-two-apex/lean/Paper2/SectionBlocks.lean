module

public import Paper2.RailStationary
public import Paper2.Returns

/-! Connecting selected rails to stationary vertices inside a common slab. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {q n k : ℕ}

namespace RailDecomp

variable (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)} (hab : a ≤ b)

private theorem stationary_route_eq {r : Fin q} (hstill : D.contact a r = D.contact b r)
    {v : V} (hv : v ∈ (D.route hab r).support) : v = D.contact b r := by
  have hn := ((D.route_isPath hab r).nil_iff_eq).mpr hstill
  rw [Walk.nil_iff_support_eq] at hn
  rw [hn, List.mem_singleton] at hv
  exact hv.trans hstill

private theorem dropLast_avoids_endpoint {x y : V} {p : G.Walk x y}
    (hp : p.IsPath) (hn : ¬p.Nil) : y ∉ p.dropLast.support := by
  intro hy
  have hsplit := Walk.support_dropLast_concat hn
  have hnd : (p.dropLast.support ++ [y]).Nodup := by rw [hsplit]; exact hp.support_nodup
  exact (List.nodup_append'.mp hnd).2.2 hy (by simp)

variable {S : Set V}

/-- A connected set of advancing rails can be made into one connected
block inside a slab, with literal edges to each selected stationary root.
The rest of the stationary vertices are avoided as well. -/
theorem exists_connected_sight_block_avoiding_rail_vertices (ρ : Fin k → Fin q) (J : SimpleGraph (Fin k))
    (hJ : J.Connected)
    (hadj : ∀ ⦃i j⦄, J.Adj i j → D.BridgeAdjacent hab (ρ i) (ρ j))
    (on_rails : ∀ s ∈ S, ∃ r, s ∈ walkVertices (D.route hab r))
    (avoids : ∀ i, Disjoint (walkVertices (D.route hab (ρ i))) S)
    {targets : Set V}
    (target_link : ∀ s ∈ targets, ∃ (i : Fin k) (r : Fin q),
      D.contact a r = s ∧ D.contact b r = s ∧ D.BridgeAdjacent hab (ρ i) r) :
    ∃ B : Set V, (G.induce B).Connected ∧ B ⊆ D.cuts.slab a b ∧
      (∀ i, walkVertices (D.route hab (ρ i)) ⊆ B) ∧
      Disjoint B S ∧ ∀ s ∈ targets, ∃ x ∈ B, G.Adj s x := by
  classical
  have chosen (d : J.Dart) := hadj d.adj
  choose _ entry exit bridge _ he hx hwithin hoff using chosen
  let L : SectionRailLinks G J := {
    rail := fun i => walkVertices (D.route hab (ρ i))
    rail_connected := fun i => (D.route hab (ρ i)).connected_induce_support
    entry := entry
    exit := exit
    entry_mem := he
    exit_mem := hx
    bridge := bridge }
  have hLconn := L.connected_core hJ
  have railsIn (i : Fin k) : L.rail i ⊆ L.core :=
    fun _ hx => Or.inl (Set.mem_iUnion.mpr ⟨i, hx⟩)
  have hLsub : L.core ⊆ D.cuts.slab a b := by
    rintro x (hr | hb)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hr
      exact D.route_in_slab hab (ρ i) hi
    · obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hb
      exact hwithin d x hd
  have hLavoid : Disjoint L.core S := by
    apply Set.disjoint_left.mpr
    rintro x (hr | hb) hs
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hr
      exact Set.disjoint_left.mp (avoids i) hi hs
    · obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hb
      by_cases hentry : x = L.entry d
      · exact Set.disjoint_left.mp (avoids d.fst) (hentry.symm ▸ he d) hs
      by_cases hexit : x = L.exit d
      · exact Set.disjoint_left.mp (avoids d.snd) (hexit.symm ▸ hx d) hs
      obtain ⟨r, hr⟩ := on_rails x hs
      exact hoff d _ hd hentry hexit r hr
  have paths (s : targets) : ∃ i : Fin k, ∃ x : V, ∃ p : G.Walk x s.val,
      p.IsPath ∧ x ≠ s.val ∧ x ∈ L.rail i ∧ (∀ y ∈ p.support, y ∈ D.cuts.slab a b) ∧
      ∀ y ∈ p.support, y ≠ x → y ≠ s.val → ∀ r, y ∉ (D.route hab r).support := by
    obtain ⟨i, r, hra, hrb, hir, x, y, p, hp, hx, hy, hwithin, hoff⟩ := target_link s s.property
    have hy' := (D.stationary_route_eq hab (hra.trans hrb.symm) hy).trans hrb
    have hne : x ≠ y := fun h => Set.disjoint_left.mp (D.route_disjoint hab hab hir) hx (h.symm ▸ hy)
    subst y
    exact ⟨i, x, p, hp, hne, hx, hwithin, hoff⟩
  choose owner first p hp hne hfirst pwithin poff using paths
  have pnonempty (s : targets) : ¬(p s).Nil := fun hn => hne s hn.eq
  let tail (s : targets) := walkVertices (p s).dropLast
  let B := L.core ∪ ⋃ s : targets, tail s
  have tailSubset (s : targets) : tail s ⊆ walkVertices (p s) := by
    intro x hx
    change x ∈ (p s).dropLast.support at hx
    change x ∈ (p s).support
    have he := Walk.support_dropLast_concat (pnonempty s)
    rw [← he, List.mem_append]
    exact Or.inl hx
  have tailAvoid (s : targets) : Disjoint (tail s) S := by
    apply Set.disjoint_left.mpr
    intro x hx hs
    by_cases h : x = first s
    · exact Set.disjoint_left.mp (avoids (owner s)) (h.symm ▸ hfirst s) hs
    have hy : x ≠ s.val := by
      intro he
      change x ∈ (p s).dropLast.support at hx
      exact dropLast_avoids_endpoint (hp s) (pnonempty s) (he ▸ hx)
    obtain ⟨r, hr⟩ := on_rails x hs
    exact poff s _ (tailSubset s hx) h hy r hr
  have hBloc : (G.induce B).Connected := by
    obtain ⟨x⟩ := hLconn.nonempty
    apply SimpleGraph.induce_connected_of_patches x.val (Or.inl x.property)
    rintro y (hy | hy)
    · exact ⟨L.core, subset_union_left, x.property, hy, hLconn.preconnected x ⟨y, hy⟩⟩
    · obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hy
      have hcont := SimpleGraph.induce_union_connected hLconn.preconnected
        (p s).dropLast.connected_induce_support.preconnected
        ⟨first s, railsIn (owner s) (hfirst s), (p s).dropLast.start_mem_support⟩
      exact ⟨L.core ∪ tail s, union_subset subset_union_left
        ((subset_iUnion tail s).trans subset_union_right),
        Or.inl x.property, Or.inr hs, hcont.preconnected _ _⟩
  refine ⟨B, hBloc, union_subset hLsub ?_, fun i => (railsIn i).trans subset_union_left,
    hLavoid.union_left ?_, ?_⟩
  · exact iUnion_subset (fun s _ hx => pwithin s _ (tailSubset s hx))
  · apply Set.disjoint_left.mpr
    intro x hx hs
    obtain ⟨s, hxt⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (tailAvoid s) hxt hs
  · intro s hs
    let w : targets := ⟨s, hs⟩
    exact ⟨(p w).penultimate, Or.inr (mem_iUnion.mpr ⟨w, (p w).dropLast.end_mem_support⟩),
      ((p w).adj_penultimate (pnonempty w)).symm⟩


/-- The sight block specialization where all forbidden vertices are
stationary, witnessed on the left portal. -/
theorem exists_connected_sight_block (ρ : Fin k → Fin q) (J : SimpleGraph (Fin k))
    (hJ : J.Connected)
    (hadj : ∀ ⦃i j⦄, J.Adj i j → D.BridgeAdjacent hab (ρ i) (ρ j))
    (stationary_portal : ∀ s ∈ S, ∃ r, D.contact a r = s)
    (avoids : ∀ i, Disjoint (walkVertices (D.route hab (ρ i))) S)
    {targets : Set V}
    (target_link : ∀ s ∈ targets, ∃ (i : Fin k) (r : Fin q),
      D.contact a r = s ∧ D.contact b r = s ∧ D.BridgeAdjacent hab (ρ i) r) :
    ∃ B : Set V, (G.induce B).Connected ∧ B ⊆ D.cuts.slab a b ∧
      (∀ i, walkVertices (D.route hab (ρ i)) ⊆ B) ∧
      Disjoint B S ∧ ∀ s ∈ targets, ∃ x ∈ B, G.Adj s x :=
  D.exists_connected_sight_block_avoiding_rail_vertices hab ρ J hJ (fun _ _ h => hadj h)
    (by
      intro s hs
      obtain ⟨r, rfl⟩ := stationary_portal s hs
      exact ⟨r, (D.route hab r).start_mem_support⟩) avoids target_link

/-- Move any recorded recurrent adjacency into the first fine section of
an arbitrary nonempty slab and then into the slab itself. -/
theorem Homogeneous.bridgeAdjacent_in_slab {D : RailDecomp G q (n + 1)}
    (hD : D.Homogeneous) {a b : Fin (n + 1)} (hab : a < b) (j : Fin n)
    {r s : Fin q} (h : D.BridgeAdjacent (show j.castSucc ≤ j.succ from Nat.le_succ _) r s) :
    D.BridgeAdjacent hab.le r s := by
  let i : Fin n := ⟨a.val, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
  exact (D.bridgeAdjacent_iff_exists_fine hab).mpr
    ⟨i, le_rfl, hab, (hD.bridgeAdjacent j i r s).mp h⟩

/-- The sight block in any nonempty interval of a homogeneous
decomposition, from adjacencies recorded in one fine section. -/
theorem Homogeneous.connected_sight_block {D : RailDecomp G q (n + 1)}
    (hD : D.Homogeneous) {a b : Fin (n + 1)} (hab : a < b) (j : Fin n)
    (ρ : Fin k → Fin q) (J : SimpleGraph (Fin k)) (hJ : J.Connected)
    (hρ : ∀ i, ¬ D.Stationary (ρ i))
    (hadj : ∀ ⦃r s⦄, J.Adj r s →
      D.BridgeAdjacent (show j.castSucc ≤ j.succ from Nat.le_succ _) (ρ r) (ρ s))
    {targets : Set V}
    (hattach : ∀ x ∈ targets, ∃ (i : Fin k) (r : Fin q),
      D.Stationary r ∧ D.contact 0 r = x ∧
      D.BridgeAdjacent (show j.castSucc ≤ j.succ from Nat.le_succ _) (ρ i) r) :
    ∃ B : Set V, (G.induce B).Connected ∧ B ⊆ D.cuts.slab a b ∧
      (∀ i, walkVertices (D.route hab.le (ρ i)) ⊆ B) ∧
      Disjoint B D.stationaryVertices ∧ ∀ s ∈ targets, ∃ x ∈ B, G.Adj s x := by
  apply D.exists_connected_sight_block hab.le ρ J hJ
  · exact fun _ _ h => hD.bridgeAdjacent_in_slab hab j (hadj h)
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, hr a⟩
  · exact fun i => D.route_avoids_stationary hab.le (hρ i)
  · intro x hx
    obtain ⟨i, r, hr, hrx, he⟩ := hattach x hx
    exact ⟨i, r, (hr a).trans hrx, (hr b).trans hrx, hD.bridgeAdjacent_in_slab hab j he⟩

end RailDecomp

end Paper2
