module

public import Paper2.InternalRailLadder
public import Paper2.PlanarK33Subdivision

/-! The returned rails used inside the rural path component. -/

@[expose] public section

namespace Paper2.RuralStrip

open Set SimpleGraph OffsidePinwheel Handoff

variable {V : Type} {G : SimpleGraph V} {q n : ℕ} {D : RailDecomp G q (n + 1)}

namespace ReturnFrame

variable (F : Paper2.ReturnFrame q (n + 1)) (ρ : Fin 2 ↪ Fin q)
variable (deleted : Set V)

abbrev ReturnedPair :=
  TwoReturns G (D.contact F.innerLeft ∘ ρ) (D.contact F.innerRight ∘ ρ)
    (F.retainedVertices D (range ρ) (range ρ) deleted)

theorem return_hits_rail (R : ReturnedPair (D := D) F ρ deleted)
    {s t : Fin 2} {x : V} (hx : x ∈ walkVertices (R.path s))
    (hr : x ∈ F.middleRail D (ρ t)) :
    x = D.contact F.innerLeft (ρ s) ∨ x = D.contact F.innerRight (ρ (returnSide R.crossed s)) := by
  by_contra! h
  have hmem := R.in_retained s hx
  have hnom : x ∈ F.nominatedVertices D (range ρ) false ∪ F.nominatedVertices D (range ρ) true := by
    by_contra hn
    exact hmem.2 (Or.inr ⟨mem_iUnion₂.mpr ⟨ρ t, mem_range_self t, hr⟩, hn⟩)
  apply R.avoids_ports s hx h.1 h.2
  rcases hnom with ⟨r, ⟨t, rfl⟩, he⟩ | ⟨r, ⟨t, rfl⟩, he⟩
  · exact Or.inl ⟨t, he⟩
  · exact Or.inr ⟨t, he⟩

theorem straight_return_disjoint_rim (R : ReturnedPair (D := D) F ρ deleted)
    (straight : R.crossed = false) {s t : Fin 2} (hne : s ≠ t) :
    Disjoint (walkVertices (R.path s)) (F.middleRail D (ρ t)) := by
  apply Set.disjoint_left.mpr
  intro x hx hr
  rcases return_hits_rail F ρ deleted R hx hr with h | h
  · exact Set.disjoint_left.mp (D.route_disjoint F.middleOrder F.middleOrder (ρ.injective.ne hne))
      ((D.route F.middleOrder (ρ s)).start_mem_support) (h ▸ hr)
  · rw [straight] at h
    have he : x = D.contact F.innerRight (ρ s) := h
    exact Set.disjoint_left.mp (D.route_disjoint F.middleOrder F.middleOrder (ρ.injective.ne hne))
      ((D.route F.middleOrder (ρ s)).end_mem_support) (he ▸ hr)

theorem acquired_returns [Finite V] (hconn : IsSevenConnected G) (hom : D.Homogeneous)
    (moving : ∀ i, ¬ D.Stationary (ρ i)) (delete_stat : deleted ⊆ D.stationaryVertices)
    (delete_size : deleted.ncard ≤ 3) : Nonempty (ReturnedPair (D := D) F ρ deleted) := by
  have hheld : range ρ ⊆ D.movingRails := by rintro _ ⟨i, rfl⟩; exact moving i
  have hcard : (range ρ).ncard = 2 := by rw [Set.ncard_range_of_injective ρ.injective, Nat.card_fin]
  exact twoReturns_of_frame D F hconn hom ρ hheld (subset_refl _) delete_stat (by omega)

private theorem rim_length (hom : D.Homogeneous) (s : Fin 2) (moving : ¬ D.Stationary (ρ s)) :
    1 < (D.route F.middleOrder (ρ s)).length := by
  classical
  have strict {a b : Fin (n + 1)} (h : a < b) : D.position (ρ s) a < D.position (ρ s) b := by
    refine (D.ordered (ρ s) h.le).lt_of_ne (fun he => RailDecomp.neq_of_not_stationary hom h moving ?_)
    change D.position (ρ s) a = D.position (ρ s) b at he
    rw [← D.getVert_position (ρ s) a, ← D.getVert_position (ρ s) b, he]
  have h₁ := strict F.before_middle
  have h₂ := strict F.after_middle
  rw [RailDecomp.route_length]
  omega

/-- An untwisted pairing closes the two literal rail walks into disjoint
cycles, containing all their intermediate rung feet. -/
theorem straight_cycles_with_returns (hom : D.Homogeneous) (R : ReturnedPair (D := D) F ρ deleted)
    (straight : R.crossed = false) (moving : ∀ i, ¬ D.Stationary (ρ i))
    (delete_stat : deleted ⊆ D.stationaryVertices) :
    ∃ back : ∀ s, G.Walk (D.contact F.innerRight (ρ s)) (D.contact F.innerLeft (ρ s)),
      let C := fun s => (D.route F.middleOrder (ρ s)).append (back s)
      (∀ s, (C s).IsCycle) ∧
      (∀ s, walkVertices (C s) = F.middleRail D (ρ s) ∪ walkVertices (R.path s)) ∧
      (Pairwise fun s t => Disjoint (walkVertices (C s)) (walkVertices (C t))) ∧
      ∀ s, Disjoint (walkVertices (C s)) deleted := by
  let back (s : Fin 2) : G.Walk (D.contact F.innerRight (ρ s)) (D.contact F.innerLeft (ρ s)) :=
    (R.path s).reverse.copy (by rw [straight]; rfl) rfl
  let C (s : Fin 2) := (D.route F.middleOrder (ρ s)).append (back s)
  have support (s : Fin 2) : walkVertices (back s) = walkVertices (R.path s) := by
    ext x
    simp [walkVertices, back]
  have hC (s : Fin 2) : walkVertices (C s) = F.middleRail D (ρ s) ∪ walkVertices (R.path s) := by
    ext x
    change x ∈ ((D.route F.middleOrder (ρ s)).append (back s)).support ↔ _
    rw [Walk.mem_support_append_iff]
    exact or_congr Iff.rfl (Set.ext_iff.mp (support s) x)
  refine ⟨back, ?_, hC, ?_, ?_⟩
  · intro s
    let p := D.route F.middleOrder (ρ s)
    let q := back s
    have hp := D.route_isPath F.middleOrder (ρ s)
    have hq : q.IsPath := by simpa [q, back] using (R.isPath s).reverse
    have avoid_start {x y : V} {p : G.Walk x y} (hp : p.IsPath) : x ∉ p.support.tail := by
      have h := hp.support_nodup
      rw [← p.cons_tail_support] at h
      exact (List.nodup_cons.mp h).1
    apply hp.isCycle_append hq _ (Or.inl (rim_length F ρ hom s (moving s)))
    intro x hx hy
    have hy' : x ∈ walkVertices (R.path s) := support s ▸ List.mem_of_mem_tail hy
    rcases return_hits_rail F ρ deleted R hy' (List.mem_of_mem_tail hx) with h | h
    · exact avoid_start hp (h ▸ hx)
    · rw [straight] at h
      have he : x = D.contact F.innerRight (ρ s) := h
      exact avoid_start hq (he ▸ hy)
  · intro s t hne
    rw [hC, hC]
    exact ((D.route_disjoint F.middleOrder F.middleOrder (ρ.injective.ne hne)).union_right
      (straight_return_disjoint_rim F ρ deleted R straight hne.symm).symm).union_left
      ((straight_return_disjoint_rim F ρ deleted R straight hne).union_right (R.disjoint hne))
  · intro s
    rw [hC]
    apply Disjoint.union_left
    · exact (D.route_avoids_stationary F.middleOrder (moving s)).mono_right delete_stat
    · exact Set.disjoint_left.mpr fun x hx hh => (R.in_retained s hx).2 (Or.inl hh)

theorem straight_cycles (hom : D.Homogeneous) (R : ReturnedPair (D := D) F ρ deleted)
    (straight : R.crossed = false) (moving : ∀ i, ¬ D.Stationary (ρ i))
    (delete_stat : deleted ⊆ D.stationaryVertices) :
    ∃ C : ∀ s, G.Walk (D.contact F.innerLeft (ρ s)) (D.contact F.innerLeft (ρ s)),
      (∀ s, (C s).IsCycle) ∧
      (∀ s, walkVertices (C s) = F.middleRail D (ρ s) ∪ walkVertices (R.path s)) ∧
      (Pairwise fun s t => Disjoint (walkVertices (C s)) (walkVertices (C t))) ∧
      ∀ s, Disjoint (walkVertices (C s)) deleted := by
  obtain ⟨back, hCycle, hSupport, hDisjoint, hAvoid⟩ :=
    straight_cycles_with_returns F ρ deleted hom R straight moving delete_stat
  exact ⟨fun s => (D.route F.middleOrder (ρ s)).append (back s), hCycle, hSupport, hDisjoint, hAvoid⟩

/-- A rung in a strict middle slab has no point on either return. -/
theorem rung_disjoint_return (hom : D.Homogeneous) (R : ReturnedPair (D := D) F ρ deleted)
    (moving : ∀ i, ¬ D.Stationary (ρ i))
    {a b : Fin (n + 1)} {hab : a ≤ b} (ha : F.innerLeft < a) (hb : b < F.innerRight)
    (W : SlabRung D hab ρ) (s : Fin 2) :
    Disjoint (walkVertices W.walk) (walkVertices (R.path s)) := by
  apply Set.disjoint_left.mpr
  intro x hx hr
  have hpos := W.in_slab hx
  have hn := Set.disjoint_left.mp (W.avoids_stationary moving (empty_subset _)) hx
  have outsideLeft (t : Fin 2) : x ≠ D.contact F.innerLeft (ρ t) := by
    intro he
    have h := D.cuts.portal_subset_slab (a := F.innerLeft) (b := F.innerLeft) le_rfl le_rfl
      ((D.contact_mem F.innerLeft (ρ t)).2)
    exact Set.disjoint_left.mp (RailDecomp.slabs_inter_disjoint_off_stationary hom (a := F.innerLeft) ha)
      ⟨he.symm ▸ h, hn⟩ ⟨hpos, hn⟩
  have outsideRight (t : Fin 2) : x ≠ D.contact F.innerRight (ρ t) := by
    intro he
    have h := D.cuts.portal_subset_slab (a := F.innerRight) (b := F.innerRight) le_rfl le_rfl
      ((D.contact_mem F.innerRight (ρ t)).2)
    exact Set.disjoint_left.mp (RailDecomp.slabs_inter_disjoint_off_stationary hom (d := F.innerRight) hb)
      ⟨hpos, hn⟩ ⟨he.symm ▸ h, hn⟩
  have contradiction (t : Fin 2) (ht : x = W.foot t) : False := by
    have h := D.route_support_mono F.middleOrder hab ha.le hb.le (ρ t) (W.foot_mem t)
    exact (return_hits_rail F ρ deleted R hr (ht.symm ▸ h)).elim (outsideLeft _) (outsideRight _)
  by_cases h₀ : x = W.foot 0
  · exact contradiction 0 h₀
  by_cases h₁ : x = W.foot 1
  · exact contradiction 1 h₁
  apply F.off_rails_avoids_retained D ha.le hb.le hpos _ (R.in_retained s hr)
  intro r h
  apply W.clean x hx h₀ h₁ r (by simp)
  change x ∈ ({z | z ∈ (D.route hab r).support} : Set V)
  rw [← D.route_support_restrict F.middleOrder hab ha.le hb.le]
  exact ⟨h, hpos⟩

end ReturnFrame

end Paper2.RuralStrip
