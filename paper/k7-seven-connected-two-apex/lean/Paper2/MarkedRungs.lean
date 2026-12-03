module

public import Paper2.SectionComponents

@[expose] public section

namespace Paper2

open GraphMinor Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {q n : ℕ}

namespace RailDecomp

/-- A rung through an off-rail bridge and a contact path from a literal
common neighbour in that bridge to an interior vertex of the rung. -/
theorem SlabBridge.marked_rung {D : RailDecomp G q (n + 1)} {a b : Fin (n + 1)}
    (hab : a ≤ b) (C : D.SlabBridge hab) {r s : Fin q} (hrs : r ≠ s)
    (hr : C.attaches r) (hs : C.attaches s) (w : D.slabOffRails hab) (hw : w ∈ C.supp) :
    ∃ (x y mark : V) (p : G.Walk x y) (c : G.Walk w.val mark),
      x ∈ (D.route hab r).support ∧ y ∈ (D.route hab s).support ∧
      p.IsPath ∧ c.IsPath ∧ mark ∈ p.support ∧ mark ≠ x ∧ mark ≠ y ∧
      (∀ z ∈ p.support, z ≠ x → z ≠ y → z ∈ Subtype.val '' C.supp) ∧
      (∀ z ∈ c.support, z ∈ Subtype.val '' C.supp) ∧
      ∀ z ∈ c.support, z ≠ mark → z ∉ p.support := by
  classical
  obtain ⟨x, hx, u, hu, hux⟩ := hr
  obtain ⟨y, hy, v, hv, hvy⟩ := hs
  let K := Subtype.val '' C.supp
  have hK : (G.induce K).Connected := by
    let f : C.toSimpleGraph →g G.induce K :=
      ⟨fun v => ⟨v.val.val, v.val, v.property, rfl⟩, fun h => h⟩
    refine C.connected_toSimpleGraph.map f ?_
    rintro ⟨x, z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have hK' : K ⊆ D.slabOffRails hab := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have hxK : x ∉ K := fun h => D.outside_on_rail hab (hK' h) r hx
  have hyK : y ∉ K := fun h => D.outside_on_rail hab (hK' h) s hy
  have hxy : x ≠ y := fun h => Set.disjoint_left.1 (D.route_disjoint hab hab hrs) hx (h ▸ hy)
  have huK : u.val ∈ K := ⟨u, hu, rfl⟩
  have hvK : v.val ∈ K := ⟨v, hv, rfl⟩
  have hwK : w.val ∈ K := ⟨w, hw, rfl⟩
  let incl : G.induce K →g G := ⟨Subtype.val, fun h => h⟩
  have mapped {u v : K} (q : (G.induce K).Walk u v) (z : V) (h : z ∈ (q.map incl).support) :
      z ∈ K := by
    rw [Walk.support_map] at h
    obtain ⟨z', _, rfl⟩ := List.mem_map.1 h
    exact z'.2
  obtain ⟨uv⟩ := hK.preconnected ⟨u.val, huK⟩ ⟨v.val, hvK⟩
  let bridge := (uv.map incl).bypass
  have hbK z (hz : z ∈ bridge.support) : z ∈ K :=
    mapped uv z ((uv.map incl).support_bypass_subset_support hz)
  let through := bridge.cons hux.symm
  have hPrefix : through.IsPath :=
    (uv.map incl).bypass_isPath.cons fun h => hxK (hbK _ h)
  have hyPrefix : y ∉ through.support := by
    intro h
    exact (List.mem_cons.1 h).elim hxy.symm (fun hm => hyK (hbK _ hm))
  let p := through.concat hvy
  have pPath : p.IsPath := hPrefix.concat hyPrefix hvy
  have pK z (hz : z ∈ p.support) (hzx : z ≠ x) (hzy : z ≠ y) : z ∈ K := by
    change z ∈ (through.concat hvy).support at hz
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    exact hbK z ((List.mem_cons.1 (hz.resolve_right hzy)).resolve_left hzx)
  have huP : u.val ∈ p.support := by
    change u.val ∈ (through.concat hvy).support
    rw [Walk.support_concat]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ bridge.start_mem_support)
  obtain ⟨wu⟩ := hK.preconnected ⟨w.val, hwK⟩ ⟨u.val, huK⟩
  let p' := wu.map incl
  let targets := p.support.toFinset
  have hn : (targets.filter fun z => z ∈ p'.support).Nonempty :=
    ⟨u.val, Finset.mem_filter.2
      ⟨List.mem_toFinset.2 huP, p'.end_mem_support⟩⟩
  obtain ⟨mark, hm, hm', hf⟩ := p'.exists_mem_support_forall_mem_support_imp_eq targets hn
  let c := p'.takeUntil mark hm'
  have hcS z (hz : z ∈ c.bypass.support) : z ∈ p'.support :=
    p'.support_takeUntil_subset_support hm' (c.support_bypass_subset_support hz)
  have hmark := mapped wu mark hm'
  exact ⟨x, y, mark, p, c.bypass, hx, hy, pPath, c.bypass_isPath,
    List.mem_toFinset.1 hm, fun e => hxK (e ▸ hmark), fun e => hyK (e ▸ hmark),
    pK, fun z hz => mapped wu z (hcS z hz), fun z hz hn' hp =>
      hn' (hf z (List.mem_toFinset.2 hp) (c.support_bypass_subset_support hz))⟩

end RailDecomp
end Paper2
