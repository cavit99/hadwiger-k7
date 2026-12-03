module

public import Paper2.HandoffTwists
public import Paper2.RailStationary
public import Paper2.Returns

@[expose] public section

namespace Paper2

open Set SimpleGraph

namespace RailDecomp

variable {V : Type} {G : SimpleGraph V} {q n : ℕ}

/-- The paths along two active rails meet the four twist contacts in
opposite orders with respect to the two crossing connections. -/
structure OrderedTwist (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)}
    (hab : a ≤ b) (r s : Fin q) (reserved : Set V) where
  earlyX : V
  lateX : V
  earlyY : V
  lateY : V
  paths : Handoff.CrossedPaths G reserved earlyX lateX earlyY lateY
  x_order : ∃ i j, i < j ∧ j ≤ (D.route hab r).length ∧
    (D.route hab r).getVert i = earlyX ∧ (D.route hab r).getVert j = lateX
  y_order : ∃ i j, i < j ∧ j ≤ (D.route hab s).length ∧
    (D.route hab s).getVert i = earlyY ∧ (D.route hab s).getVert j = lateY

private theorem route_order_in_separated_slabs {D : RailDecomp G q (n + 1)} (hD : D.Homogeneous)
    {a b a₁ b₁ a₂ b₂ : Fin (n + 1)} (hab : a ≤ b) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (hleft : a ≤ a₁) (hgap : b₁ < a₂) (hright : b₂ ≤ b) {r : Fin q} (hr : ¬ D.Stationary r)
    {x y : V} (hx : x ∈ (D.route h₁ r).support) (hy : y ∈ (D.route h₂ r).support) :
    ∃ i j, i < j ∧ j ≤ (D.route hab r).length ∧
      (D.route hab r).getVert i = x ∧ (D.route hab r).getVert j = y := by
  classical
  obtain ⟨i, hix, hai, hib⟩ := D.route_vertex_position h₁ r hx
  obtain ⟨j, hjy, haj, hjb⟩ := D.route_vertex_position h₂ r hy
  have hA : D.position r a ≤ i := (D.ordered r hleft).trans hai
  have hB : j ≤ D.position r b := hjb.trans (D.ordered r hright)
  have hlt : D.position r b₁ < D.position r a₂ := by
    apply lt_of_le_of_ne (D.ordered r hgap.le)
    intro he
    exact neq_of_not_stationary hD hgap hr
      ((D.getVert_position r b₁).symm.trans
        ((congrArg (D.rail r).walk.getVert he).trans (D.getVert_position r a₂)))
  have hij := hib.trans_lt (hlt.trans_le haj)
  have hi := Nat.sub_le_sub_right (hij.le.trans hB) (D.position r a)
  have hj := Nat.sub_le_sub_right hB (D.position r a)
  refine ⟨i - D.position r a, j - D.position r a, by omega, D.route_length hab r ▸ hj, ?_, ?_⟩
  · rwa [D.route_getVert hab r hi, Nat.add_sub_of_le hA]
  · rwa [D.route_getVert hab r hj, Nat.add_sub_of_le (hA.trans hij.le)]

private theorem bridge_path_avoids_stationary {D : RailDecomp G q (n + 1)} {a b : Fin (n + 1)}
    (hab : a ≤ b) {r s : Fin q} (hr : ¬ D.Stationary r) (hs : ¬ D.Stationary s)
    {x y : V} {p : G.Walk x y}
    (hx : x ∈ (D.route hab r).support) (hy : y ∈ (D.route hab s).support)
    (hi : ∀ z ∈ p.support, z ≠ x → z ≠ y → ∀ t, z ∉ (D.route hab t).support) :
    Disjoint (walkVertices p) D.stationaryVertices := by
  apply Set.disjoint_left.2
  intro z hzp hzs
  by_cases hzx : z = x
  · exact Set.disjoint_left.1 (D.route_avoids_stationary hab hr) (hzx.symm ▸ hx) hzs
  by_cases hzy : z = y
  · exact Set.disjoint_left.1 (D.route_avoids_stationary hab hs) (hzy.symm ▸ hy) hzs
  obtain ⟨t, ht, rfl⟩ := hzs
  exact hi _ hzp hzx hzy t ((ht a) ▸ (D.route hab t).start_mem_support)

/-- Three spaced bridge witnesses in a triangle of advancing rails supply
a twist on two rails. The detour may use the third rail and avoids every
other rail internally, so other moving or stationary rails remain available. -/
theorem orderedTwist_of_triangle {D : RailDecomp G q (n + 1)} (hD : D.Homogeneous)
    {a b c d e f : Fin (n + 1)} (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (hbc : b < c) (hde : d < e) {r s t : Fin q}
    (hr : ¬ D.Stationary r) (hs : ¬ D.Stationary s) (ht : ¬ D.Stationary t)
    (B₁ : D.BridgeAdjacent hab r t) (B₂ : D.BridgeAdjacent hcd r s)
    (B₃ : D.BridgeAdjacent hef t s) :
    let haf := hab.trans (hbc.le.trans (hcd.trans (hde.le.trans hef)))
    Nonempty (D.OrderedTwist haf r s (⋃ k : {k : Fin q // k ≠ t}, walkVertices (D.route haf k.val))) := by
  classical
  let ad := hab.trans (hbc.le.trans hcd)
  let df := hde.le.trans hef
  let af := ad.trans df
  let R := ⋃ k : {k : Fin q // k ≠ t}, walkVertices (D.route af k.val)
  obtain ⟨hrt, x, z, p, hp, hx, hz, hpSlab, hpOff⟩ := B₁
  obtain ⟨hrs, x', y', u, hu, hx', hy', huSlab, huOff⟩ := B₂
  obtain ⟨hts, z', y, v, hv, hz', hy, hvSlab, hvOff⟩ := B₃
  let T := walkVertices (D.route af t)
  have hzt : z ∈ T := D.route_support_mono af hab le_rfl (hbc.le.trans (hcd.trans df)) t hz
  have hzt' : z' ∈ T := D.route_support_mono af hef (ad.trans hde.le) le_rfl t hz'
  have hpath : (G.induce T).Connected := (D.route af t).connected_induce_support
  obtain ⟨tw⟩ := hpath.preconnected ⟨z, hzt⟩ ⟨z', hzt'⟩
  let mid := tw.map (Embedding.induce T).toHom
  let outer := (p.append mid).append v
  let ip z := z ∈ p.support
  let iv z := z ∈ v.support
  have midIn (x : V) (hm : x ∈ mid.support) : x ∈ T := by
    change x ∈ (tw.map (Embedding.induce T).toHom).support at hm
    rw [Walk.support_map] at hm
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hm
    exact z.2
  have outIn (x : V) (ho : x ∈ outer.support) : ip x ∨ x ∈ T ∨ iv x := by
    rcases (Walk.mem_support_append_iff _ _).1 ho with h | h
    · exact ((Walk.mem_support_append_iff _ _).1 h).elim Or.inl (fun hm => Or.inr (Or.inl (midIn x hm)))
    · exact Or.inr (Or.inr h)
  have within (i j : Fin (n + 1)) {u v : V} (w : G.Walk u v)
      (hU : ∀ z ∈ w.support, z ∈ D.cuts.slab i j)
      (hA : Disjoint (walkVertices w) D.stationaryVertices) :
      walkVertices w ⊆ D.cuts.slab i j \ D.stationaryVertices :=
    fun _ hw => ⟨hU _ hw, fun hm => Set.disjoint_left.1 hA hw hm⟩
  have hpW := within a b p hpSlab (bridge_path_avoids_stationary hab hr ht hx hz hpOff)
  have huW := within c d u huSlab (bridge_path_avoids_stationary hcd hr hs hx' hy' huOff)
  have hvW := within e f v hvSlab (bridge_path_avoids_stationary hef ht hs hz' hy hvOff)
  have hd₁ : Disjoint (walkVertices p) (walkVertices u) :=
    (slabs_inter_disjoint_off_stationary hD (a := a) (d := d) hbc).mono hpW huW
  have hd₃ : Disjoint (walkVertices u) (walkVertices v) :=
    (slabs_inter_disjoint_off_stationary hD (a := c) (d := f) hde).mono huW hvW
  have hd₂ : Disjoint T (walkVertices u) := by
    apply Set.disjoint_left.2
    intro z hzT hzu
    have hlocal : z ∈ (D.route hcd t).support := by
      change z ∈ ({w | w ∈ (D.route hcd t).support} : Set V)
      rw [← D.route_support_restrict af hcd (hab.trans hbc.le) df t]
      exact ⟨hzT, huSlab z hzu⟩
    have hxz : z ≠ x' := fun e => Set.disjoint_left.1 (D.route_disjoint hcd hcd hrt) hx' (e ▸ hlocal)
    have hyz : z ≠ y' := fun e => Set.disjoint_left.1 (D.route_disjoint hcd hcd hts) hlocal (e.symm ▸ hy')
    exact huOff z hzu hxz hyz t hlocal
  have avoidT : Disjoint T R := by
    apply Set.disjoint_left.2
    intro z hz hR
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hR
    exact Set.disjoint_left.1 (D.route_disjoint af af k.2.symm) hz hk
  have clean_bridge {i j : Fin (n + 1)} (hij : i ≤ j) (ha : a ≤ i) (hb : j ≤ f)
      {x₀ y₀ : V} {w : G.Walk x₀ y₀}
      (hU : ∀ z ∈ w.support, z ∈ D.cuts.slab i j)
      (hO : ∀ z ∈ w.support, z ≠ x₀ → z ≠ y₀ → ∀ k, z ∉ (D.route hij k).support)
      {z : V} (hwz : z ∈ w.support) (hzR : z ∈ R) : z = x₀ ∨ z = y₀ := by
    by_contra! hn
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hzR
    apply hO z hwz hn.1 hn.2 k
    change z ∈ ({w | w ∈ (D.route hij k.val).support} : Set V)
    rw [← D.route_support_restrict af hij ha hb]
    exact ⟨hk, hU z hwz⟩
  refine ⟨⟨x, x', y', y, ⟨outer.bypass, u, outer.bypass_isPath, hu, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · apply Set.disjoint_left.2
    intro z hz hzu
    rcases outIn z (outer.support_bypass_subset_support hz) with hpz | htz | hvz
    · exact Set.disjoint_left.1 hd₁ hpz hzu
    · exact Set.disjoint_left.1 hd₂ htz hzu
    · exact Set.disjoint_left.1 hd₃ hzu hvz
  · intro w hw hR
    rcases outIn w (outer.support_bypass_subset_support hw) with hpw | htw | hvw
    · exact Or.inl ((clean_bridge hab le_rfl (hbc.le.trans (hcd.trans df)) hpSlab hpOff hpw hR).resolve_right
        (fun he => Set.disjoint_left.1 avoidT (he.symm ▸ hzt) hR))
    · exact (Set.disjoint_left.1 avoidT htw hR).elim
    · exact Or.inr ((clean_bridge hef (ad.trans hde.le) le_rfl hvSlab hvOff hvw hR).resolve_left
        (fun he => Set.disjoint_left.1 avoidT (he.symm ▸ hzt') hR))
  · exact fun z hz hR => clean_bridge hcd (hab.trans hbc.le) df huSlab huOff hz hR
  · exact route_order_in_separated_slabs hD af hab hcd le_rfl hbc df hr hx hx'
  · exact route_order_in_separated_slabs hD af hcd hef (hab.trans hbc.le) hde le_rfl hs hy' hy

end RailDecomp

end Paper2
