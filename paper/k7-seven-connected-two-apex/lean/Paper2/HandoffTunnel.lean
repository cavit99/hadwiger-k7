module

public import Paper2.Basic

@[expose] public section

namespace Paper2.Handoff

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

private theorem append_of_unique_contact {a b c : V} {p : G.Walk a b} {q : G.Walk b c}
    (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ v ∈ p.support, v ∈ q.support → v = b) : (p.append q).IsPath := by
  apply (Walk.isPath_append p q).mpr
  refine ⟨hp, hq.tail, ?_⟩
  intro v hv hw
  have hvb := h v hv (List.mem_of_mem_tail hw)
  have hnot : b ∉ q.support.tail := by
    have hd := hq.support_nodup
    rw [← q.cons_tail_support] at hd
    exact (List.nodup_cons.mp hd).1
  exact hnot (hvb ▸ hw)

/-- Replacement of a rail interval by an arch, preserving its two ends
and the unchanged leading and trailing parts. -/
def archRail {a b c d : V} (before : G.Walk a b) (arch : G.Walk b c)
    (after : G.Walk c d) : G.Walk a d :=
  (before.append arch).append after

theorem archRail_isPath {a b c d : V} {before : G.Walk a b} {arch : G.Walk b c}
    {after : G.Walk c d}
    (hBefore : before.IsPath) (hArch : arch.IsPath) (hAfter : after.IsPath)
    (hNear : ∀ v ∈ before.support, v ∈ arch.support → v = b)
    (hFar : ∀ v ∈ arch.support, v ∈ after.support → v = c)
    (hEnds : ∀ v ∈ before.support, v ∉ after.support) :
    (archRail before arch after).IsPath := by
  apply append_of_unique_contact (append_of_unique_contact hBefore hArch hNear) hAfter
  intro v hv hw
  exact ((before.mem_support_append_iff arch).mp hv).elim
    (fun h => (hEnds v h hw).elim) (fun h => hFar v h hw)

/-- One tunnel occurrence yields an off-rail component after replacement
by its arch. Its three contacts are the initial end of the arch and the
two original spoke endpoints. The walks in `detached` are the bypassed
rail subintervals and spoke prefixes. -/
theorem tunnel_detachment {a b c d y z : V}
    {O Y Z detached : Set V}
    (before : G.Walk a b) (arch : G.Walk b c) (after : G.Walk c d)
    (hBefore : before.IsPath) (hArch : arch.IsPath) (hAfter : after.IsPath)
    (hNear : ∀ v ∈ before.support, v ∈ arch.support → v = b)
    (hFar : ∀ v ∈ arch.support, v ∈ after.support → v = c)
    (hEnds : ∀ v ∈ before.support, v ∉ after.support)
    (hOther : ∀ v ∈ (archRail before arch after).support, v ∉ O)
    (hY : Y ⊆ O) (hZ : Z ⊆ O) (hYZ : Disjoint Y Z) (hy : y ∈ Y) (hz : z ∈ Z)
    (hLeft : ∀ v ∈ before.support, v ∉ detached)
    (hMiddle : ∀ v ∈ arch.support, v ∉ detached)
    (hRight : ∀ v ∈ after.support, v ∉ detached)
    (hOff : Disjoint detached O)
    {u vy vz : ↥detached}
    (dy : (G.induce detached).Walk u vy) (dz : (G.induce detached).Walk u vz)
    (hxu : G.Adj b u.1) (hyy : G.Adj y vy.1) (hzz : G.Adj z vz.1) :
    let rail := archRail before arch after
    let D := ({v | v ∈ rail.support} ∪ O)ᶜ
    rail.IsPath ∧ b ∈ rail.support ∧ y ∈ O ∧ z ∈ O ∧ y ≠ z ∧
      (∀ v ∈ rail.support, v ∉ O) ∧
      ∃ B : (G.induce D).ConnectedComponent,
        (∃ x ∈ B.supp, G.Adj b x.1) ∧
        (∃ x ∈ B.supp, G.Adj y x.1) ∧
        (∃ x ∈ B.supp, G.Adj z x.1) := by
  let rail := archRail before arch after
  let D := ({v | v ∈ rail.support} ∪ O)ᶜ
  show rail.IsPath ∧ b ∈ rail.support ∧ y ∈ O ∧ z ∈ O ∧ y ≠ z ∧
    (∀ v ∈ rail.support, v ∉ O) ∧ _
  have hb : b ∈ rail.support := by
    change b ∈ ((before.append arch).append after).support
    exact ((before.append arch).mem_support_append_iff after).mpr
      (Or.inl ((before.mem_support_append_iff arch).mpr (Or.inl before.end_mem_support)))
  have hSub : detached ⊆ D := by
    intro v hv h
    rcases h with hm | hm
    · change v ∈ ((before.append arch).append after).support at hm
      rcases ((before.append arch).mem_support_append_iff after).mp hm with hm | hm
      · exact ((before.mem_support_append_iff arch).mp hm).elim
          (fun q => hLeft v q hv) (fun q => hMiddle v q hv)
      · exact hRight v hm hv
    · exact Set.disjoint_left.mp hOff hv hm
  let f := G.induceHomOfLE hSub
  let B := (G.induce D).connectedComponentMk (f u)
  have hby : f vy ∈ B.supp := ConnectedComponent.sound ((dy.map f.toHom).reachable.symm)
  have hbz : f vz ∈ B.supp := ConnectedComponent.sound ((dz.map f.toHom).reachable.symm)
  refine ⟨archRail_isPath hBefore hArch hAfter hNear hFar hEnds, hb, hY hy, hZ hz, ?_,
    hOther, B, ⟨f u, rfl, hxu⟩, ⟨f vy, hby, hyy⟩, ⟨f vz, hbz, hzz⟩⟩
  intro he
  exact Set.disjoint_left.mp hYZ hy (he.symm ▸ hz)

end Paper2.Handoff
