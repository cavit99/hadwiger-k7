module

public import Paper2.SectionLocality
public import Paper2.HandoffTwists
public import Paper2.RailStationary
public import Paper2.SectionComponents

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
  forward_in_slab : walkVertices paths.forward ⊆ D.cuts.slab a b
  backward_in_slab : walkVertices paths.backward ⊆ D.cuts.slab a b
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
  refine ⟨⟨x, x', y', y, ⟨outer.bypass, u, outer.bypass_isPath, hu, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩⟩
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
  · intro z hz
    rcases outIn z (outer.support_bypass_subset_support hz) with hpz | htz | hvz
    · exact D.cuts.slab_mono le_rfl (hbc.le.trans (hcd.trans df)) (hpSlab z hpz)
    · exact D.route_in_slab af t htz
    · exact D.cuts.slab_mono (ad.trans hde.le) le_rfl (hvSlab z hvz)
  · exact fun z hz => D.cuts.slab_mono (hab.trans hbc.le) df (huSlab z hz)
  · exact route_order_in_separated_slabs hD af hab hcd le_rfl hbc df hr hx hx'
  · exact route_order_in_separated_slabs hD af hcd hef (hab.trans hbc.le) hde le_rfl hs hy' hy

/-- At most three selected advancing rails have a recurrent neighbour
outside the selected set. The two sections about their middle portal
supply a nonempty interior even for one-edge rail sections. -/
theorem Homogeneous.outside_neighbour [Finite V] {D : RailDecomp G q (n + 1)}
    (hD : D.Homogeneous) (hG : IsSevenConnected G) (hq : 7 ≤ q) (hn : 2 ≤ n)
    {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 3) (ρ : Fin k ↪ Fin q)
    (moving : ∀ i, ¬ D.Stationary (ρ i)) (j : Fin n) :
    ∃ i s, s ∉ range ρ ∧
      D.BridgeAdjacent j.castSucc_le_succ (ρ i) s := by
  classical
  let a : Fin (n + 1) := 0
  let mid : Fin (n + 1) := ⟨1, by omega⟩
  let b : Fin (n + 1) := ⟨2, by omega⟩
  have ham : a < mid := show (0 : ℕ) < 1 by decide
  have hmb : mid < b := show (1 : ℕ) < 2 by decide
  have hab := ham.trans hmb
  have advances (i : Fin k) : D.contact a (ρ i) ≠ D.contact b (ρ i) :=
    neq_of_not_stationary hD hab (moving i)
  let R := D.asSectionRailBoundary hab.le ρ ρ.injective advances
  let B := R.vertices \ R.portals
  by_contra! hnone
  have closed (i : Fin k) (s : Fin q) (hadj : D.BridgeAdjacent hab.le (ρ i) s) :
      s ∈ range ρ := by
    obtain ⟨j', _, _, he⟩ := (D.bridgeAdjacent_iff_exists_fine hab).1 hadj
    by_contra hn
    exact hnone i s hn ((hD.bridgeAdjacent j' j (ρ i) s).1 he)
  have bnon : B.Nonempty := by
    let i₀ : Fin k := ⟨0, hk⟩
    refine ⟨D.contact mid (ρ i₀), D.rail_in_advancingSection hab.le ρ i₀
      (D.contact_mem_route ham.le hmb.le (ρ i₀)), ?_⟩
    rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · change D.contact a (ρ i) = D.contact mid (ρ i₀) at hi
      by_cases e : i = i₀
      · subst i
        exact neq_of_not_stationary hD ham (moving i₀) hi
      · exact Set.disjoint_left.1 (D.disjoint (ρ.injective.ne e)) (D.contact_mem a (ρ i)).1
          (hi.symm ▸ (D.contact_mem mid (ρ i₀)).1)
    · change D.contact b (ρ i) = D.contact mid (ρ i₀) at hi
      by_cases e : i = i₀
      · subst i
        exact neq_of_not_stationary hD hmb (moving i₀) hi.symm
      · exact Set.disjoint_left.1 (D.disjoint (ρ.injective.ne e)) (D.contact_mem b (ρ i)).1
          (hi.symm ▸ (D.contact_mem mid (ρ i₀)).1)
  have snone : D.advancingSectionStationary hab.le ρ = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨s, hs, _, i, he⟩
    obtain ⟨l, rfl⟩ := closed i s he
    exact moving l hs
  have hfar : (B ∪ R.portals)ᶜ.Nonempty := by
    have hn : ¬ D.cuts.decomposition.portal a ⊆ R.portals := by
      intro h
      have hcard := Set.ncard_le_ncard h
      rw [D.portal_ncard a, R.ncard_portals] at hcard
      omega
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.1 hn
    refine ⟨x, fun h => hx' (h.elim (fun hb => Or.inl ?_) id)⟩
    exact D.advancingSection_inter_left hab.le ρ ρ.injective advances ⟨hb.1, hx⟩
  have neighbor (x : V) (hx : x ∈ B) (y : V) (e : G.Adj x y) :
      y ∈ B ∪ R.portals := by
    have hy := D.advancingSection_closed hab.le ρ ρ.injective advances
      (fun i s h => Or.inl (closed i s h)) hx.1 hx.2 e
    rw [snone, Set.union_empty] at hy
    by_cases he : y ∈ R.portals
    · exact Or.inr he
    · exact Or.inl ⟨hy, he⟩
  have hsep : (B ∪ (B ∪ R.portals)ᶜ)ᶜ ⊆ R.portals := by
    intro x hx
    by_contra! hn
    exact hx (Or.inr (fun he => he.elim (fun h => hx (Or.inl h)) hn))
  have h := hG.2 B (B ∪ R.portals)ᶜ bnon hfar
    (Set.disjoint_left.2 (fun _ hx hy => hy (Or.inl hx)))
    (fun x hx y hy e => hy (neighbor x hx y e))
  have hcard := h.trans (Set.ncard_le_ncard hsep)
  rw [R.ncard_portals] at hcard
  omega

end RailDecomp

namespace RailDecomp

/-- Enlarging a window keeps the two crossings and the order of their
ends, while restricting the new protected set back to the old slab. -/
def OrderedTwist.extend {V : Type} {G : SimpleGraph V} {q n : ℕ}
    {D : RailDecomp G q (n + 1)}
    {a b c d : Fin (n + 1)} {hab : a ≤ b} {hcd : c ≤ d}
    (ha : c ≤ a) (hb : b ≤ d) {r s : Fin q} {R T : Set V}
    (W : D.OrderedTwist hab r s R)
    (hT : T ∩ D.cuts.slab a b ⊆ R) : D.OrderedTwist hcd r s T where
  earlyX := W.earlyX
  lateX := W.lateX
  earlyY := W.earlyY
  lateY := W.lateY
  paths := {
    forward := W.paths.forward
    backward := W.paths.backward
    forward_isPath := W.paths.forward_isPath
    backward_isPath := W.paths.backward_isPath
    disjoint := W.paths.disjoint
    forward_clean := fun x hx hr => W.paths.forward_clean x hx (hT ⟨hr, W.forward_in_slab hx⟩)
    backward_clean := fun x hx hr => W.paths.backward_clean x hx (hT ⟨hr, W.backward_in_slab hx⟩) }
  forward_in_slab := W.forward_in_slab.trans (D.cuts.slab_mono ha hb)
  backward_in_slab := W.backward_in_slab.trans (D.cuts.slab_mono ha hb)
  x_order := by
    classical
    obtain ⟨i, j, hij, hj, hi, hjv⟩ := W.x_order
    have lift (k : ℕ) (hk : k ≤ (D.route hab r).length) :
        (D.route hcd r).getVert (D.position r a - D.position r c + k) =
          (D.route hab r).getVert k := by
      have hca : D.position r c ≤ D.position r a := D.ordered r ha
      have hab' : D.position r a ≤ D.position r b := D.ordered r hab
      have hbd : D.position r b ≤ D.position r d := D.ordered r hb
      rw [D.route_length] at hk
      rw [D.route_getVert hcd r (by omega), D.route_getVert hab r hk]
      congr 1
      omega
    refine ⟨_, _, Nat.add_lt_add_left hij _, ?_, (lift i (hij.le.trans hj)).trans hi,
      (lift j hj).trans hjv⟩
    have hca : D.position r c ≤ D.position r a := D.ordered r ha
    have hab' : D.position r a ≤ D.position r b := D.ordered r hab
    have hbd : D.position r b ≤ D.position r d := D.ordered r hb
    rw [D.route_length] at hj ⊢
    omega
  y_order := by
    classical
    obtain ⟨i, j, hij, hj, hi, hjv⟩ := W.y_order
    have lift (k : ℕ) (hk : k ≤ (D.route hab s).length) :
        (D.route hcd s).getVert (D.position s a - D.position s c + k) =
          (D.route hab s).getVert k := by
      have hca : D.position s c ≤ D.position s a := D.ordered s ha
      have hab' : D.position s a ≤ D.position s b := D.ordered s hab
      have hbd : D.position s b ≤ D.position s d := D.ordered s hb
      rw [D.route_length] at hk
      rw [D.route_getVert hcd s (by omega), D.route_getVert hab s hk]
      congr 1
      omega
    refine ⟨_, _, Nat.add_lt_add_left hij _, ?_, (lift i (hij.le.trans hj)).trans hi,
      (lift j hj).trans hjv⟩
    have hca : D.position s c ≤ D.position s a := D.ordered s ha
    have hab' : D.position s a ≤ D.position s b := D.ordered s hab
    have hbd : D.position s b ≤ D.position s d := D.ordered s hb
    rw [D.route_length] at hj ⊢
    omega

end RailDecomp

namespace RailDecomp

/-- The two paths in the twist alternative of the drawing lemma miss
even the rails outside its selected advancing carrier. -/
noncomputable def orderedTwist_of_boundary_paths {V : Type} {G : SimpleGraph V} {q n : ℕ}
    {D : RailDecomp G q (n + 1)} (hom : D.Homogeneous)
    {a b : Fin (n + 1)} (hab : a < b) {k : ℕ} (ρ : Fin k → Fin q)
    (inj : Function.Injective ρ) (moving : ∀ i, ¬ D.Stationary (ρ i))
    {r s : Fin k}
    (P Q : (hom.boundary ρ inj moving hab).RailPath r s)
    (disj : Disjoint (walkVertices P.walk) (walkVertices Q.walk))
    (hx : (hom.boundary ρ inj moving hab).Before r P.start Q.start)
    (hy : (hom.boundary ρ inj moving hab).Before s Q.finish P.finish) :
    D.OrderedTwist hab.le (ρ r) (ρ s) (D.slabRails hab.le) := by
  let R := hom.boundary ρ inj moving hab
  have clean (T : R.RailPath r s) (z : V) (hz : z ∈ T.walk.support)
      (hr : z ∈ D.slabRails hab.le) : z = T.start ∨ z = T.finish := by
    by_contra! hn
    obtain ⟨i, hi⟩ := D.rail_mem_of_advancingSection hab.le ρ (T.in_section hz) hr
    exact T.off_rails hz hn.1 hn.2 (mem_iUnion.2 ⟨i, hi⟩)
  exact {
    earlyX := P.start
    lateX := Q.start
    earlyY := Q.finish
    lateY := P.finish
    paths := ⟨P.walk, Q.walk, P.path, Q.path, disj, clean P, clean Q⟩
    forward_in_slab := P.in_section.trans (D.advancingSectionVertices_within hab.le ρ)
    backward_in_slab := Q.in_section.trans (D.advancingSectionVertices_within hab.le ρ)
    x_order := hx
    y_order := hy }

end RailDecomp

namespace RailDecomp

variable {V : Type} {G : SimpleGraph V} {q n : ℕ} {D : RailDecomp G q (n + 1)}
variable {a b : Fin (n + 1)} {hab : a ≤ b} {r s : Fin q} {R : Set V}

/-- A twist can be viewed with the two rails interchanged. -/
def OrderedTwist.swap (W : D.OrderedTwist hab r s R) : D.OrderedTwist hab s r R where
  earlyX := W.earlyY
  lateX := W.lateY
  earlyY := W.earlyX
  lateY := W.lateX
  paths := {
    forward := W.paths.backward.reverse
    backward := W.paths.forward.reverse
    forward_isPath := W.paths.backward_isPath.reverse
    backward_isPath := W.paths.forward_isPath.reverse
    disjoint := by simpa [Walk.support_reverse] using W.paths.disjoint.symm
    forward_clean := fun x hx hr => (W.paths.backward_clean x (by simpa [Walk.support_reverse] using hx) hr).symm
    backward_clean := fun x hx hr => (W.paths.forward_clean x (by simpa [Walk.support_reverse] using hx) hr).symm }
  forward_in_slab := fun _ hx => W.backward_in_slab (by simpa [walkVertices, Walk.support_reverse] using hx)
  backward_in_slab := fun _ hx => W.forward_in_slab (by simpa [walkVertices, Walk.support_reverse] using hx)
  x_order := W.y_order
  y_order := W.x_order

theorem OrderedTwist.bridgeAdjacent (W : D.OrderedTwist hab r s (D.slabRails hab))
    (hrs : r ≠ s) : D.BridgeAdjacent hab r s := by
  obtain ⟨i, _, _, _, hi, _⟩ := W.x_order
  obtain ⟨_, j, _, _, _, hj⟩ := W.y_order
  refine ⟨hrs, W.earlyX, W.lateY, W.paths.forward, W.paths.forward_isPath,
    hi ▸ (D.route hab r).getVert_mem_support i, hj ▸ (D.route hab s).getVert_mem_support j,
    fun _ hz => W.forward_in_slab hz, fun z hz h₀ h₁ t hm => ?_⟩
  exact (W.paths.forward_clean z hz (mem_iUnion.2 ⟨t, hm⟩)).elim h₀ h₁

end RailDecomp

end Paper2
