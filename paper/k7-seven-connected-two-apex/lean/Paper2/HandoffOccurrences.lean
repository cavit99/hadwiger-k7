module

public import Paper2.HandoffWindows

@[expose] public section

namespace Paper2.Handoff

open Set

variable {q n : ℕ}

/-- Ninety retained occurrences provide fifteen windows, with three
spaced occurrences available in each window. -/
structure SpacedOccurrences (bad : Finset (Fin n)) (F : ReturnFrame q (n + 1)) where
  order : Fin 90 ↪o Fin n
  recurrent : ∀ i, order i ∈ bad
  inside_left : ∀ i, F.innerLeft < (order i).castSucc
  inside_right : ∀ i, (order i).succ < F.innerRight

namespace SpacedOccurrences

variable {bad : Finset (Fin n)} {F : ReturnFrame q (n + 1)} (M : SpacedOccurrences bad F)

def pickIndex (i : Fin 15) (j : Fin 3) : Fin 90 :=
  ⟨6 * i.val + 2 * j.val, by have := i.isLt; have := j.isLt; omega⟩

def pick (i : Fin 15) (j : Fin 3) : Fin n := M.order (pickIndex i j)

theorem section_mem (i : Fin 15) (j : Fin 3) : M.pick i j ∈ bad :=
  M.recurrent _

theorem section_separated (i : Fin 15) {j k : Fin 3} (h : j < k) :
    (M.pick i j).succ < (M.pick i k).castSucc := by
  let middle : Fin 90 := ⟨6 * i.val + 2 * j.val + 1, by
    have := i.isLt; have := j.isLt; omega⟩
  have h₁ := M.order.strictMono (show pickIndex i j < middle from
    Nat.lt_succ_self _)
  have h₂ := M.order.strictMono (show middle < pickIndex i k by
    change j.val < k.val at h
    change 6 * i.val + 2 * j.val + 1 < 6 * i.val + 2 * k.val
    omega)
  change (M.pick i j).val + 1 < (M.pick i k).val
  exact (Nat.succ_le_of_lt h₁).trans_lt h₂

def schedule : SectionSchedule F where
  left i := (M.pick i 0).castSucc
  right i := (M.pick i 2).succ
  innerLeft := fun _ => M.inside_left _
  innerRight := fun _ => M.inside_right _
  width i := (M.pick i 0).castSucc_lt_succ.trans
    ((M.section_separated i (by decide : (0 : Fin 3) < 2)).trans (M.pick i 2).castSucc_lt_succ)
  separated {i j} h := by
    let middle : Fin 90 := ⟨6 * i.val + 5, by have := i.isLt; omega⟩
    have h₁ := M.order.strictMono (show pickIndex i 2 < middle from
      (show 6 * i.val + 2 * 2 < 6 * i.val + 5 by omega))
    have h₂ := M.order.strictMono (show middle < pickIndex j 0 by
      change i.val < j.val at h
      change 6 * i.val + 5 < 6 * j.val + 2 * 0
      omega)
    exact (Nat.succ_le_of_lt h₁).trans_lt h₂

theorem section_inside (i : Fin 15) (j : Fin 3) :
    M.schedule.left i ≤ (M.pick i j).castSucc ∧ (M.pick i j).succ ≤ M.schedule.right i := by
  have h₁ : (M.pick i 0).val ≤ (M.pick i j).val :=
    M.order.monotone (show pickIndex i 0 ≤ pickIndex i j from
      (show 6 * i.val + 2 * 0 ≤ 6 * i.val + 2 * j.val by omega))
  have h₂ : (M.pick i j).val ≤ (M.pick i 2).val :=
    M.order.monotone (show pickIndex i j ≤ pickIndex i 2 from
      (show 6 * i.val + 2 * j.val ≤ 6 * i.val + 2 * 2 by have := j.isLt; omega))
  exact ⟨h₁, Nat.succ_le_succ h₂⟩

end SpacedOccurrences

/-- The collars of Lemma 5.5 and both adjacent sections can be omitted
within the paper's threshold for recurrence. -/
theorem spacedOccurrences_of_large {bad : Finset (Fin n)}
    (h : 1000 * (q + 2) < bad.card) :
    ∃ F : ReturnFrame q (n + 1), Nonempty (SpacedOccurrences bad F) := by
  classical
  have hn : bad.card ≤ n := by simpa using (Finset.card_le_univ bad)
  let F : ReturnFrame q (n + 1) :=
    ReturnFrame.ofInterval (a := 0) (b := Fin.last n) (by simp only [Fin.val_zero, Fin.val_last, Nat.zero_add]; omega)
  let good := bad.filter (fun i => F.innerLeft < i.castSucc ∧ i.succ < F.innerRight)
  let left := bad.filter (fun i => i.castSucc ≤ F.innerLeft)
  let right := bad.filter (fun i => F.innerRight ≤ i.succ)
  have hLeft (i : Fin n) (hi : i ∈ left) : i.val < 2 * q + 2 := by
    have hm := (Finset.mem_filter.1 hi).2
    have hq := Fin.le_def.mp hm
    simp only [F, ReturnFrame.ofInterval, Fin.val_castSucc, Fin.val_zero, Nat.zero_add] at hq
    omega
  have hRight (i : Fin n) (hi : i ∈ right) : n - (i.val + 1) < 2 * q + 2 := by
    have hm := (Finset.mem_filter.1 hi).2
    have hq := Fin.le_def.mp hm
    simp only [F, ReturnFrame.ofInterval, Fin.val_succ, Fin.val_last] at hq
    omega
  have hcLeft : left.card ≤ 2 * q + 2 := by
    let f (i : ↥left) : Fin (2 * q + 2) := ⟨i.val.val, hLeft _ i.2⟩
    have injective : Function.Injective f := fun _ _ h =>
      Subtype.ext (Fin.ext (congrArg (Fin.val : Fin (2 * q + 2) → ℕ) h))
    simpa using Fintype.card_le_of_injective f injective
  have hcRight : right.card ≤ 2 * q + 2 := by
    let f (i : ↥right) : Fin (2 * q + 2) := ⟨n - (i.val.val + 1), hRight _ i.2⟩
    have injective : Function.Injective f := by
      intro i j he
      have he' := congrArg (Fin.val : Fin (2 * q + 2) → ℕ) he
      change n - (i.val.val + 1) = n - (j.val.val + 1) at he'
      have hi := i.val.isLt
      have hj := j.val.isLt
      exact Subtype.ext (Fin.ext (by omega))
    simpa using Fintype.card_le_of_injective f injective
  have cover : bad ⊆ good ∪ (left ∪ right) := by
    intro i hi
    by_cases hl : F.innerLeft < i.castSucc
    · by_cases hr : i.succ < F.innerRight
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hl, hr⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hi, not_lt.mp hr⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hi, not_lt.mp hl⟩))
  have hc : bad.card ≤ good.card + (left.card + right.card) :=
    (Finset.card_le_card cover).trans (Finset.card_union_le _ _ |>.trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have hgood : 90 ≤ good.card := by omega
  let order := good.orderEmbOfCardLe hgood
  have membership (i : Fin 90) := Finset.mem_filter.mp (good.orderEmbOfCardLe_mem hgood i)
  exact ⟨F, ⟨⟨order, fun i => (membership i).1, fun i => (membership i).2.1,
    fun i => (membership i).2.2⟩⟩⟩


open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {D : RailDecomp G q (n + 1)}
variable {F : ReturnFrame q (n + 1)}

/-- An adjacent rail outside the active rails is protected if it moves
and its single vertex is deleted if it is stationary. -/
theorem SectionSchedule.hasK7Minor_of_external_hub_links [Finite V] (S : SectionSchedule F)
    (hom : D.Homogeneous) (hG : IsSevenConnected G) (ρ : Fin 2 ↪ Fin q)
    {detours active : Set (Fin q)} (hsize : active.ncard ≤ 4) (hActive : active ⊆ D.movingRails)
    (hRails : range ρ ⊆ active) (hDetours : detours ⊆ active) (hsep : Disjoint (range ρ) detours)
    (W : S.LocalGates (D := D) ρ detours) {hub : Fin q} (hHub : hub ∉ active)
    (rung : ∀ i : Fin 3, S.HasLink (D := D) detours (contactWindow (rungZone i)) (ρ 0) (ρ 1))
    (spoke : ∀ i : Fin 6, S.HasLink (D := D) detours (contactWindow (spokeZone i)) (ρ 0) hub) :
    HasK7Minor G := by
  classical
  by_cases hs : D.Stationary hub
  · let deleted := ({D.contact 0 hub} : Set V)
    have hDeleted : deleted ⊆ D.stationaryVertices := by
      rintro _ rfl
      exact ⟨hub, hs, rfl⟩
    have budget : deleted.ncard + active.ncard + 2 ≤ 7 := by
      simp only [deleted, Set.ncard_singleton]
      omega
    have hsafe : F.middleRail D hub ⊆ deleted :=
      (D.stationary_route_support F.middleOrder hs).subset
    exact S.hasK7Minor_of_gates ρ hom hG W hActive hRails hDeleted budget hDetours hsep hub
      (fun h => hHub (hRails h)) (fun h => hHub (hDetours h)) (Or.inr hsafe) rung spoke
  · let held := insert hub active
    have hActive' : active ⊆ held := Set.subset_insert _ _
    have hHeld : held ⊆ D.movingRails := Set.insert_subset hs hActive
    have huge := Set.ncard_insert_le hub active
    have budget : (∅ : Set V).ncard + held.ncard + 2 ≤ 7 := by
      simp only [Set.ncard_empty, Nat.zero_add]
      change (insert hub active).ncard + 2 ≤ 7
      omega
    exact S.hasK7Minor_of_gates ρ hom hG W hHeld (hRails.trans hActive') (empty_subset _) budget
      (hDetours.trans hActive') hsep hub (fun h => hHub (hRails h)) (fun h => hHub (hDetours h))
      (Or.inl (mem_insert _ _)) rung spoke

theorem SectionSchedule.hasK7Minor_of_external_hub [Finite V] (S : SectionSchedule F)
    (hom : D.Homogeneous) (hG : IsSevenConnected G) (ρ : Fin 2 ↪ Fin q)
    {detours active : Set (Fin q)} (hsize : active.ncard ≤ 4) (hActive : active ⊆ D.movingRails)
    (hRails : range ρ ⊆ active) (hDetours : detours ⊆ active) (hsep : Disjoint (range ρ) detours)
    (W : S.LocalGates (D := D) ρ detours) {hub : Fin q} (hHub : hub ∉ active)
    (j : Fin n) (xy : D.BridgeAdjacent j.castSucc_le_succ (ρ 0) (ρ 1))
    (xz : D.BridgeAdjacent j.castSucc_le_succ (ρ 0) hub) : HasK7Minor G :=
  S.hasK7Minor_of_external_hub_links hom hG ρ hsize hActive hRails hDetours hsep W hHub
    (fun i => S.hasLink_of_bridge detours
      (hom.bridgeAdjacent_in_slab (S.width (contactWindow (rungZone i))) j xy))
    (fun i => S.hasLink_of_bridge detours
      (hom.bridgeAdjacent_in_slab (S.width (contactWindow (spokeZone i))) j xz))

/-- A repeated literal twist on two named advancing rails with a recurrent
outside neighbour is excluded at the paper's threshold. -/
theorem recurring_twist_hasK7Minor [Finite V] (hom : D.Homogeneous) (hG : IsSevenConnected G)
    (ρ : Fin 2 ↪ Fin q) (moving : range ρ ⊆ D.movingRails)
    {hub : Fin q} (hHub : hub ∉ range ρ) (j : Fin n)
    (xy : D.BridgeAdjacent j.castSucc_le_succ (ρ 0) (ρ 1))
    (xz : D.BridgeAdjacent j.castSucc_le_succ (ρ 0) hub)
    (bad : Finset (Fin n)) (hbad : 1000 * (q + 2) < bad.card)
    (twist : ∀ i ∈ bad, Nonempty (D.OrderedTwist i.castSucc_le_succ (ρ 0) (ρ 1)
      (D.slabRails i.castSucc_le_succ))) : HasK7Minor G := by
  classical
  obtain ⟨F, ⟨M⟩⟩ := spacedOccurrences_of_large hbad
  let S := M.schedule
  have gates : S.LocalGates (D := D) ρ ∅ := fun i => by
    let j := M.pick (gateWindow i) 1
    have h := M.section_inside (gateWindow i) 1
    let W := (twist j (M.section_mem (gateWindow i) 1)).some
    apply W.extend h.1 h.2
    intro z hz
    obtain ⟨r, hr⟩ := mem_iUnion.1 hz.1
    apply mem_iUnion.2
    refine ⟨r.val, ?_⟩
    change z ∈ ({x | x ∈ (D.route j.castSucc_le_succ r.val).support} : Set V)
    rw [← D.route_support_restrict (S.width (gateWindow i)).le j.castSucc_le_succ h.1 h.2]
    exact ⟨hr, hz.2⟩
  have hcard : (range ρ).ncard = 2 := by rw [ncard_range_of_injective ρ.injective, Nat.card_fin]
  exact S.hasK7Minor_of_external_hub hom hG ρ (by omega) moving Subset.rfl (empty_subset _)
    (disjoint_empty _) gates hHub j xy xz

/-- A triangle on three advancing rails yields seven disjointly
supported crossings and is incompatible with a recurrent outside
neighbour when the grouped chain contains enough sections. -/
theorem advancing_triangle_hasK7Minor [Finite V] (hom : D.Homogeneous) (hG : IsSevenConnected G)
    (ρ : Fin 2 ↪ Fin q) (moving : range ρ ⊆ D.movingRails) {t hub : Fin q}
    (ht : t ∉ range ρ) (htMoving : ¬ D.Stationary t) (hHub : hub ∉ insert t (range ρ))
    (j : Fin n) (xy : D.BridgeAdjacent j.castSucc_le_succ (ρ 0) (ρ 1))
    (xt : D.BridgeAdjacent j.castSucc_le_succ (ρ 0) t)
    (ty : D.BridgeAdjacent j.castSucc_le_succ t (ρ 1))
    (xz : D.BridgeAdjacent j.castSucc_le_succ (ρ 0) hub) (hlen : 1000 * (q + 2) < n) :
    HasK7Minor G := by
  classical
  obtain ⟨F, ⟨M⟩⟩ := spacedOccurrences_of_large (bad := Finset.univ) (by simpa using hlen)
  let S := M.schedule
  have gates : S.LocalGates (D := D) ρ {t} := fun i => by
    let i₀ := M.pick (gateWindow i) 0
    let i₁ := M.pick (gateWindow i) 1
    let i₂ := M.pick (gateWindow i) 2
    have h₀₁ : i₀.succ < i₁.castSucc := M.section_separated (gateWindow i) (by decide)
    have h₁₂ : i₁.succ < i₂.castSucc := M.section_separated (gateWindow i) (by decide)
    have mov (r : Fin 2) : ¬ D.Stationary (ρ r) := moving ⟨r, rfl⟩
    let W := (RailDecomp.orderedTwist_of_triangle hom i₀.castSucc_le_succ i₁.castSucc_le_succ
      i₂.castSucc_le_succ h₀₁ h₁₂ (mov 0) (mov 1) htMoving
      ((hom.bridgeAdjacent j i₀ (ρ 0) t).mp xt)
      ((hom.bridgeAdjacent j i₁ (ρ 0) (ρ 1)).mp xy)
      ((hom.bridgeAdjacent j i₂ t (ρ 1)).mp ty)).some
    exact W.extend le_rfl le_rfl (fun z hz => by
      obtain ⟨r, hr⟩ := mem_iUnion.1 hz.1
      exact mem_iUnion.2 ⟨⟨r.val, r.property⟩, hr⟩)
  have hcard : (range ρ).ncard = 2 := by rw [ncard_range_of_injective ρ.injective, Nat.card_fin]
  have hsize : (insert t (range ρ)).ncard ≤ 4 :=
    (Set.ncard_insert_le _ _).trans (by omega)
  have hSep : Disjoint (range ρ) {t} := disjoint_singleton_right.mpr ht
  exact S.hasK7Minor_of_external_hub hom hG ρ hsize (insert_subset htMoving moving)
    (subset_insert _ _) (singleton_subset_iff.mpr (mem_insert _ _)) hSep gates hHub j xy xz


/-- The outside-neighbour argument removes the outside contact from the
hypotheses of the advancing-triangle exclusion. -/
theorem no_advancing_triangle [Finite V] (hom : D.Homogeneous) (hG : IsSevenConnected G)
    (hfree : ¬ HasK7Minor G) (hq : 7 ≤ q) (hlen : 1000 * (q + 2) < n)
    (σ : Fin 3 ↪ Fin q) (moving : ∀ i, ¬ D.Stationary (σ i))
    (j : Fin n) (adjacent : ∀ ⦃r s⦄, r ≠ s → D.BridgeAdjacent j.castSucc_le_succ (σ r) (σ s)) :
    False := by
  classical
  obtain ⟨i, hub, hHub, hAdj⟩ := hom.outside_neighbour hG hq (by omega)
    (k := 3) (by decide) (by decide) σ moving j
  let τ := Equiv.swap (0 : Fin 3) i
  let ρ : Fin 2 ↪ Fin q := ⟨fun r => σ (τ (r.castAdd 1)),
    σ.injective.comp (τ.injective.comp (Fin.castAdd_injective 2 1))⟩
  let t := σ (τ 2)
  have hρ : range ρ ⊆ range σ := by
    rintro _ ⟨r, rfl⟩
    exact ⟨τ (r.castAdd 1), rfl⟩
  have hX : ρ 0 = σ i := by
    change σ (τ 0) = σ i
    simp [τ]
  have ht : t ∉ range ρ := by
    rintro ⟨r, hr⟩
    have he := τ.injective (σ.injective hr)
    have hrval := congrArg (Fin.val : Fin 3 → ℕ) he
    have := r.isLt
    simp only [Fin.val_castAdd] at hrval
    omega
  have hHub' : hub ∉ insert t (range ρ) := fun h =>
    hHub (insert_subset (mem_range_self _) hρ h)
  have hxy : D.BridgeAdjacent j.castSucc_le_succ (ρ 0) (ρ 1) :=
    adjacent (fun he => (by decide : (0 : Fin 3) ≠ 1) (τ.injective he))
  have hxt : D.BridgeAdjacent j.castSucc_le_succ (ρ 0) t :=
    adjacent (fun he => (by decide : (0 : Fin 3) ≠ 2) (τ.injective he))
  have hty : D.BridgeAdjacent j.castSucc_le_succ t (ρ 1) :=
    adjacent (fun he => (by decide : (2 : Fin 3) ≠ 1) (τ.injective he))
  exact hfree (advancing_triangle_hasK7Minor hom hG ρ
    (by rintro _ ⟨r, rfl⟩; exact moving (τ (r.castAdd 1))) ht (moving (τ 2)) hHub' j hxy hxt hty
    (hX.symm ▸ hAdj) hlen)

/-- After banning advancing triangles, a single off-rail component
cannot attach to three advancing rails in any slab of the chain. -/
theorem no_advancing_triple_bridge [Finite V] (hom : D.Homogeneous) (hG : IsSevenConnected G)
    (hfree : ¬ HasK7Minor G) (hq : 7 ≤ q) (hlen : 1000 * (q + 2) < n) (j : Fin n)
    {a b : Fin (n + 1)} (hab : a < b) (C : D.SlabBridge hab.le)
    (σ : Fin 3 ↪ Fin q) (moving : ∀ i, ¬ D.Stationary (σ i)) (attach : ∀ i, C.attaches (σ i)) :
    False := by
  apply no_advancing_triangle hom hG hfree hq hlen σ moving j
  intro r s hne
  have adj := RailDecomp.SlabBridge.bridgeAdjacent (attach r) (attach s)
    (fun he => hne (σ.injective he))
  obtain ⟨i, _, _, hAdj⟩ := (D.bridgeAdjacent_iff_exists_fine hab).mp adj
  exact (hom.bridgeAdjacent i j (σ r) (σ s)).mp hAdj


/-- On a long homogeneous chain, literal twists on any fixed pair of
advancing rails occur at most as often as allowed in Lemma 5.6. -/
theorem recurring_twist_bound [Finite V] (hom : D.Homogeneous) (hG : IsSevenConnected G)
    (hfree : ¬ HasK7Minor G) (hq : 7 ≤ q) (ρ : Fin 2 ↪ Fin q)
    (moving : ∀ r, ¬ D.Stationary (ρ r))
    (bad : Finset (Fin n))
    (twist : ∀ i ∈ bad, Nonempty (D.OrderedTwist i.castSucc_le_succ (ρ 0) (ρ 1)
      (D.slabRails i.castSucc_le_succ))) : bad.card ≤ 1000 * (q + 2) := by
  classical
  by_contra! hbad
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < bad.card)
  have hn : bad.card ≤ n := by simpa using Finset.card_le_univ bad
  have xy := (twist j hj).some.bridgeAdjacent (fun he => (by decide : (0 : Fin 2) ≠ 1) (ρ.injective he))
  obtain ⟨r, hub, hHub, hAdj⟩ :=
    hom.outside_neighbour hG hq (by omega) (k := 2) (by decide) (by decide) ρ moving j
  fin_cases r
  · exact hfree (recurring_twist_hasK7Minor hom hG ρ
      (by rintro _ ⟨s, rfl⟩; exact moving s) hHub j xy hAdj bad hbad twist)
  · let τ : Fin 2 ≃ Fin 2 := Fin.revPerm
    let σ := τ.toEmbedding.trans ρ
    have hσ : range σ = range ρ := by
      ext x
      constructor
      · rintro ⟨s, hs⟩
        exact ⟨τ s, hs⟩
      · rintro ⟨s, hs⟩
        exact ⟨τ.symm s, (congrArg ρ (τ.apply_symm_apply s)).trans hs⟩
    apply hfree (recurring_twist_hasK7Minor hom hG σ (hσ.symm ▸
      (show range ρ ⊆ D.movingRails from by rintro _ ⟨s, rfl⟩; exact moving s))
      (fun h => hHub (hσ ▸ h)) j (D.bridgeAdjacent_symm _ xy) hAdj bad hbad ?_)
    intro i hi
    exact ⟨(twist i hi).some.swap⟩

end Paper2.Handoff
