module

public import Paper2.CleanAdvancingInterval

@[expose] public section

namespace Paper2.Handoff

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {q n : ℕ} {D : RailDecomp G q (n + 1)}

private theorem SlabLink.avoids_stationary {a b : Fin (n + 1)} {hab : a ≤ b}
    {detours : Set (Fin q)} (hMove : detours ⊆ D.movingRails) {r s : Fin q}
    (hr : ¬ D.Stationary r) (hs : ¬ D.Stationary s)
    {x y : V} {p : G.Walk x y}
    (hx : x ∈ (D.route hab r).support) (hy : y ∈ (D.route hab s).support)
    (off : ∀ z ∈ p.support, z ≠ x → z ≠ y → z ∉ slabReserved D hab detours) :
    Disjoint (walkVertices p) D.stationaryVertices := by
  apply Set.disjoint_left.2
  intro z hz hstat
  by_cases hzx : z = x
  · exact Set.disjoint_left.1 (D.route_avoids_stationary hab hr) (hzx.symm ▸ hx) hstat
  by_cases hzy : z = y
  · exact Set.disjoint_left.1 (D.route_avoids_stationary hab hs) (hzy.symm ▸ hy) hstat
  obtain ⟨t, ht, eq⟩ := hstat
  exact off z hz hzx hzy (mem_iUnion.2 ⟨⟨t, fun h => hMove h ht⟩,
    (eq.symm.trans (ht a).symm) ▸ (D.route hab t).start_mem_support⟩)

/-- Three spaced slabs through a claw spine supply the same crossing as
four claw levels. The first and last slab each use two spokes and a
spine interval, and the middle one connects its two spokes along the
spine. Only the outer crossing can use the third leaf. -/
theorem orderedTwist_of_claw (hom : D.Homogeneous)
    {a b c d e f : Fin (n + 1)} (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (hbc : b < c) (hde : d < e) {r s t o : Fin q}
    (hr : ¬ D.Stationary r) (hs : ¬ D.Stationary s)
    (ht : ¬ D.Stationary t) (ho : ¬ D.Stationary o)
    (hrt : r ≠ t) (hts : t ≠ s) (hto : t ≠ o)
    (first : SlabLink D hab {o} r t) (middle : SlabLink D hcd {o} r s)
    (last : SlabLink D hef {o} t s) :
    let haf := hab.trans (hbc.le.trans (hcd.trans (hde.le.trans hef)))
    Nonempty (D.OrderedTwist haf r s (slabReserved D haf {o, t})) := by
  classical
  let ad := hab.trans (hbc.le.trans hcd)
  let df := hde.le.trans hef
  let af := ad.trans df
  let R := slabReserved D af {o, t}
  obtain ⟨x, z, p, _, hx, hz, hpSlab, hpOff⟩ := first
  obtain ⟨x', y', u, hu, hx', hy', huSlab, huOff⟩ := middle
  obtain ⟨z', y, v, hv, hz', hy, hvSlab, hvOff⟩ := last
  let T := walkVertices (D.route af t)
  have hzt : z ∈ T := D.route_support_mono af hab le_rfl (hbc.le.trans (hcd.trans df)) t hz
  have hzt' : z' ∈ T := D.route_support_mono af hef (ad.trans hde.le) le_rfl t hz'
  have hpath : (G.induce T).Connected := (D.route af t).connected_induce_support
  obtain ⟨tw⟩ := hpath.preconnected ⟨z, hzt⟩ ⟨z', hzt'⟩
  let mid := tw.map (Embedding.induce T).toHom
  let outer := (p.append mid).append v
  have midIn (x : V) (hm : x ∈ mid.support) : x ∈ T := by
    change x ∈ (tw.map (Embedding.induce T).toHom).support at hm
    rw [Walk.support_map] at hm
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hm
    exact z.2
  have outIn (x : V) (hx : x ∈ outer.bypass.support) :
      x ∈ p.support ∨ x ∈ T ∨ x ∈ v.support := by
    rcases (Walk.mem_support_append_iff _ _).1 (outer.support_bypass_subset_support hx) with h | h
    · exact ((Walk.mem_support_append_iff _ _).1 h).elim Or.inl (fun hm => Or.inr (Or.inl (midIn x hm)))
    · exact Or.inr (Or.inr h)
  have hstationary : ({o} : Set (Fin q)) ⊆ D.movingRails := singleton_subset_iff.2 ho
  have within {i j : Fin (n + 1)} {u v : V} {w : G.Walk u v}
      (hU : walkVertices w ⊆ D.cuts.slab i j)
      (hA : Disjoint (walkVertices w) D.stationaryVertices) :
      walkVertices w ⊆ D.cuts.slab i j \ D.stationaryVertices :=
    fun _ hw => ⟨hU hw, fun hm => Set.disjoint_left.1 hA hw hm⟩
  have hpW := within hpSlab (SlabLink.avoids_stationary hstationary hr ht hx hz hpOff)
  have huW := within huSlab (SlabLink.avoids_stationary hstationary hr hs hx' hy' huOff)
  have hvW := within hvSlab (SlabLink.avoids_stationary hstationary ht hs hz' hy hvOff)
  have hd₁ : Disjoint (walkVertices p) (walkVertices u) :=
    (RailDecomp.slabs_inter_disjoint_off_stationary hom (a := a) (d := d) hbc).mono hpW huW
  have hd₃ : Disjoint (walkVertices u) (walkVertices v) :=
    (RailDecomp.slabs_inter_disjoint_off_stationary hom (a := c) (d := f) hde).mono huW hvW
  have hd₂ : Disjoint T (walkVertices u) := by
    apply Set.disjoint_left.2
    intro z hzT hzu
    have hlocal : z ∈ (D.route hcd t).support := by
      change z ∈ ({w | w ∈ (D.route hcd t).support} : Set V)
      rw [← D.route_support_restrict af hcd (hab.trans hbc.le) df t]
      exact ⟨hzT, huSlab hzu⟩
    have hxz : z ≠ x' := fun e => Set.disjoint_left.1 (D.route_disjoint hcd hcd hrt) hx' (e ▸ hlocal)
    have hyz : z ≠ y' := fun e => Set.disjoint_left.1 (D.route_disjoint hcd hcd hts) hlocal (e.symm ▸ hy')
    exact huOff z hzu hxz hyz (mem_iUnion.2 ⟨⟨t, hto⟩, hlocal⟩)
  have avoidT : Disjoint T R := by
    apply Set.disjoint_left.2
    intro z hz hR
    obtain ⟨k, hk⟩ := mem_iUnion.1 hR
    exact Set.disjoint_left.1 (D.route_disjoint af af
      (fun he : t = k.val => k.property (Or.inr (he ▸ mem_singleton t)))) hz hk
  have clean_link {i j : Fin (n + 1)} (hij : i ≤ j) (ha : a ≤ i) (hb : j ≤ f)
      {x₀ y₀ : V} {w : G.Walk x₀ y₀}
      (hU : walkVertices w ⊆ D.cuts.slab i j)
      (hO : ∀ z ∈ w.support, z ≠ x₀ → z ≠ y₀ → z ∉ slabReserved D hij {o})
      {z : V} (hwz : z ∈ w.support) (hzR : z ∈ R) : z = x₀ ∨ z = y₀ := by
    by_contra! hn
    obtain ⟨k, hk⟩ := mem_iUnion.1 hzR
    apply hO z hwz hn.1 hn.2
    refine mem_iUnion.2 ⟨⟨k.val, fun he => k.property (Or.inl he)⟩, ?_⟩
    change z ∈ ({w | w ∈ (D.route hij k.val).support} : Set V)
    rw [← D.route_support_restrict af hij ha hb]
    exact ⟨hk, hU hwz⟩
  refine ⟨⟨x, x', y', y, ⟨outer.bypass, u, outer.bypass_isPath, hu, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩⟩
  · apply Set.disjoint_left.2
    intro z hz hzu
    rcases outIn z hz with hpz | htz | hvz
    · exact Set.disjoint_left.1 hd₁ hpz hzu
    · exact Set.disjoint_left.1 hd₂ htz hzu
    · exact Set.disjoint_left.1 hd₃ hzu hvz
  · intro w hw hR
    rcases outIn w hw with hpw | htw | hvw
    · exact Or.inl ((clean_link hab le_rfl (hbc.le.trans (hcd.trans df)) hpSlab hpOff hpw hR).resolve_right
        (fun he => Set.disjoint_left.1 avoidT (he.symm ▸ hzt) hR))
    · exact (Set.disjoint_left.1 avoidT htw hR).elim
    · exact Or.inr ((clean_link hef (ad.trans hde.le) le_rfl hvSlab hvOff hvw hR).resolve_left
        (fun he => Set.disjoint_left.1 avoidT (he.symm ▸ hzt') hR))
  · exact fun z hz hR => clean_link hcd (hab.trans hbc.le) df huSlab huOff hz hR
  · intro z hz
    rcases outIn z hz with hpz | htz | hvz
    · exact D.cuts.slab_mono le_rfl (hbc.le.trans (hcd.trans df)) (hpSlab hpz)
    · exact D.route_in_slab af t htz
    · exact D.cuts.slab_mono (ad.trans hde.le) le_rfl (hvSlab hvz)
  · exact fun z hz => D.cuts.slab_mono (hab.trans hbc.le) df (huSlab hz)
  · exact RailDecomp.route_order_in_separated_slabs hom af hab hcd le_rfl hbc df hr hx hx'
  · exact RailDecomp.route_order_in_separated_slabs hom af hcd hef (hab.trans hbc.le) hde le_rfl hs hy' hy


/-- A claw on advancing rails with a recurrent outside neighbour yields
the three-handoff minor. The neighbour may attach at the spine, in which
case a fresh spine interval relays every hub contact. -/
theorem external_claw_hasK7Minor [Finite V] (hom : D.Homogeneous) (hG : IsSevenConnected G)
    (ρ : Fin 2 ↪ Fin q) (moving : ∀ r, ¬ D.Stationary (ρ r)) {o t hub : Fin q}
    (ho : o ∉ insert t (range ρ)) (ht : t ∉ range ρ)
    (oMoving : ¬ D.Stationary o) (tMoving : ¬ D.Stationary t)
    (hubNew : hub ∉ insert o (insert t (range ρ))) (j : Fin n)
    (ox : D.BridgeAdjacent j.castSucc_le_succ o (ρ 0))
    (oy : D.BridgeAdjacent j.castSucc_le_succ o (ρ 1))
    (ot : D.BridgeAdjacent j.castSucc_le_succ o t)
    (hubAdj : D.BridgeAdjacent j.castSucc_le_succ (ρ 0) hub ∨
      D.BridgeAdjacent j.castSucc_le_succ o hub) (hlen : 1000 * (q + 2) < n) :
    HasK7Minor G := by
  classical
  obtain ⟨F, ⟨M⟩⟩ := spacedOccurrences_of_large (bad := Finset.univ) (by simpa using hlen)
  let S := M.schedule
  have xne : ρ 0 ≠ t := fun he => ht ⟨0, he⟩
  have yne : t ≠ ρ 1 := fun he => ht ⟨1, he.symm⟩
  have one : t ≠ o := fun he => ho (he ▸ mem_insert _ _)
  have inSlab {r s : Fin q} {i : Fin n} (adj : D.BridgeAdjacent j.castSucc_le_succ r s) :
      D.BridgeAdjacent i.castSucc_le_succ r s := (hom.bridgeAdjacent j i r s).mp adj
  have gates : S.LocalGates (D := D) ρ {o, t} := fun i => by
    let i₀ := M.pick (gateWindow i) 0
    let i₁ := M.pick (gateWindow i) 1
    let i₂ := M.pick (gateWindow i) 2
    have h₀₁ : i₀.succ < i₁.castSucc := M.section_separated (gateWindow i) (by decide)
    have h₁₂ : i₁.succ < i₂.castSucc := M.section_separated (gateWindow i) (by decide)
    have h₀ : SlabLink D i₀.castSucc_le_succ {o} (ρ 0) t :=
      SlabLink.via_rail {o} (mem_singleton _) (inSlab (D.bridgeAdjacent_symm _ ox)) (inSlab ot)
    have h₁ : SlabLink D i₁.castSucc_le_succ {o} (ρ 0) (ρ 1) :=
      SlabLink.via_rail {o} (mem_singleton _) (inSlab (D.bridgeAdjacent_symm _ ox)) (inSlab oy)
    have h₂ : SlabLink D i₂.castSucc_le_succ {o} t (ρ 1) :=
      SlabLink.via_rail {o} (mem_singleton _) (inSlab (D.bridgeAdjacent_symm _ ot)) (inSlab oy)
    let W := (orderedTwist_of_claw hom i₀.castSucc_le_succ i₁.castSucc_le_succ i₂.castSucc_le_succ
      h₀₁ h₁₂ (moving 0) (moving 1) tMoving oMoving xne yne one h₀ h₁ h₂).some
    exact W.extend le_rfl le_rfl (fun _ hz => hz.1)
  have via (i : Fin 15) := hom.bridgeAdjacent_in_slab (S.width i) j (D.bridgeAdjacent_symm _ ox)
  have rung (i : Fin 3) : S.HasLink (D := D) {o, t} (contactWindow (rungZone i)) (ρ 0) (ρ 1) :=
    S.hasLink_via_rail {o, t} (mem_insert _ _) (via _)
      (hom.bridgeAdjacent_in_slab (S.width _) j oy)
  have spoke (i : Fin 6) : S.HasLink (D := D) {o, t} (contactWindow (spokeZone i)) (ρ 0) hub := by
    rcases hubAdj with h | h
    · exact S.hasLink_of_bridge {o, t} (hom.bridgeAdjacent_in_slab (S.width _) j h)
    · exact S.hasLink_via_rail {o, t} (mem_insert _ _) (via _)
        (hom.bridgeAdjacent_in_slab (S.width _) j h)
  let active : Set (Fin q) := insert o (insert t (range ρ))
  have hcard : (range ρ).ncard = 2 := by rw [ncard_range_of_injective ρ.injective, Nat.card_fin]
  have hsize : active.ncard ≤ 4 := by
    have h₁ := Set.ncard_insert_le t (range ρ)
    have h₂ := Set.ncard_insert_le o (insert t (range ρ))
    change (insert o (insert t (range ρ))).ncard ≤ 4
    omega
  have hDetour : ({o, t} : Set (Fin q)) ⊆ active := by
    rintro z (rfl | rfl)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_insert _ _)
  have hSep : Disjoint (range ρ) {o, t} := by
    apply Set.disjoint_left.2
    rintro z hz (rfl | rfl)
    · exact ho (Or.inr hz)
    · exact ht hz
  have hActive : active ⊆ D.movingRails :=
    insert_subset oMoving (insert_subset tMoving (by rintro _ ⟨r, rfl⟩; exact moving r))
  exact S.hasK7Minor_of_external_hub_links hom hG ρ hsize hActive
    ((subset_insert _ _).trans (subset_insert _ _)) hDetour hSep gates hubNew rung spoke

/-- Every advancing claw in a sufficiently long homogeneous chain is
isolated from the remaining rails, including the stationary rails. -/
theorem advancing_claw_isolated [Finite V] (hom : D.Homogeneous) (hG : IsSevenConnected G)
    (hfree : ¬ HasK7Minor G) (σ : Fin 4 ↪ Fin q) (moving : ∀ i, ¬ D.Stationary (σ i))
    (j : Fin n) (claw : ∀ i : Fin 4, i ≠ 0 → D.BridgeAdjacent j.castSucc_le_succ (σ 0) (σ i))
    (hlen : 1000 * (q + 2) < n) (i : Fin 4) {hub : Fin q} (hHub : hub ∉ range σ) :
    ¬ D.BridgeAdjacent j.castSucc_le_succ (σ i) hub := by
  classical
  intro hAdj
  let chosen : Fin 4 := if i = 0 then 1 else i
  have hchosen : chosen ≠ 0 := by simp [chosen]; split <;> simp_all
  let τ := Equiv.swap (1 : Fin 4) chosen
  have hτ₀ : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hchosen)
  let ρ : Fin 2 ↪ Fin q := ⟨fun r => σ (τ (r.castAdd 1).succ),
    σ.injective.comp (τ.injective.comp (Fin.succ_injective _ |>.comp (Fin.castAdd_injective 2 1)))⟩
  let t := σ (τ 3)
  have hρ : range ρ ⊆ range σ := by
    rintro _ ⟨r, rfl⟩
    exact ⟨τ (r.castAdd 1).succ, rfl⟩
  have hNonzero (r : Fin 4) (hr : r ≠ 0) : τ r ≠ 0 :=
    fun h => hr (τ.injective (h.trans hτ₀.symm))
  have hX : ρ 0 = σ chosen := by change σ (τ 1) = σ chosen; simp [τ]
  have ht : t ∉ range ρ := by
    rintro ⟨r, hr⟩
    have eq := congrArg (Fin.val : Fin 4 → ℕ) (τ.injective (σ.injective hr))
    have := r.isLt
    simp only [Fin.val_succ, Fin.val_castAdd] at eq
    omega
  have ho : σ 0 ∉ insert t (range ρ) := by
    rintro (he | ⟨r, he⟩)
    · exact hNonzero 3 (by decide) (σ.injective he.symm)
    · exact hNonzero (r.castAdd 1).succ (Fin.succ_ne_zero _) (σ.injective he)
  have hHub' : hub ∉ insert (σ 0) (insert t (range ρ)) := fun h =>
    hHub (insert_subset (mem_range_self _) (insert_subset (mem_range_self _) hρ) h)
  have hSpoke : D.BridgeAdjacent j.castSucc_le_succ (ρ 0) hub ∨
      D.BridgeAdjacent j.castSucc_le_succ (σ 0) hub := by
    by_cases hi : i = 0
    · exact Or.inr (hi ▸ hAdj)
    · exact Or.inl ((hX.trans (congrArg σ (ite_eq_right hi : chosen = i))).symm ▸ hAdj)
  exact hfree (external_claw_hasK7Minor hom hG ρ (fun r => moving (τ (r.castAdd 1).succ)) ho ht
    (moving 0) (moving (τ 3)) hHub' j
    (claw (τ 1) (hNonzero 1 (by decide))) (claw (τ 2) (hNonzero 2 (by decide)))
    (claw (τ 3) (hNonzero 3 (by decide))) hSpoke hlen)

end Paper2.Handoff
