module

public import Paper2.CyclicSectionAssembly

/-! The rooted cycle models survive the unique allocation of portal edges. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {q n t : ℕ}

namespace AdvancingSections

variable {D : RailDecomp G q (n + 1)} {ρ : Fin t ↪ Fin q}

/-- A rooted cycle from the guarded fine sections remains a minor after
each edge in the left seam is moved to the preceding layer. -/
theorem layer_rooted_cycle {D₀ : RailDecomp G q (n + 1)} (hD₀ : D₀.Homogeneous)
    {m : ℕ} (e : Fin (m + 1) → Fin (n + 1)) (he : StrictMono e) (i : Fin m)
    (hsize : (e i.castSucc).val + 1 + 2 * t ≤ (e i.succ).val)
    (hmoving : ∀ r, ¬ D₀.Stationary (ρ r)) (j : Fin n)
    (recurrent : ∀ ⦃r s⦄, (railCycle t).Adj r s →
      D₀.BridgeAdjacent j.castSucc_le_succ (ρ r) (ρ s)) :
    let D := D₀.select e he
    let L := layer D ρ i
    ∃ M : MinorModel (railCycle t) L.coe,
      ∀ r (x : L.verts), x.val ∈ walkVertices (D.route i.castSucc_le_succ (ρ r)) → x ∈ M.bag r := by
  dsimp only
  let D := D₀.select e he
  let L := layer D ρ i
  have hab := (he i.castSucc_lt_succ).le
  obtain ⟨M, hrail, hcarrier, hcontact⟩ :=
    hD₀.rooted_ring_with_guard hab 1 hsize ρ hmoving j recurrent
  have hone {r : Fin t} {x : V} (hx : x ∈ M.bag r)
      (hp : x ∈ endpoints D ρ i.castSucc) : x = D.contact i.castSucc (ρ r) := by
    obtain ⟨s, rfl⟩ := hp
    have hs : D.contact i.castSucc (ρ s) ∈ M.bag s :=
      hrail s (D₀.contact_mem_route le_rfl hab (ρ s))
    by_cases hrs : r = s
    · rw [hrs]
    · exact (Set.disjoint_left.mp (M.disjoint hrs) hx hs).elim
  have hsafe {r : Fin t} {x y : V} (hx : x ∈ M.bag r)
      (hy : y ∈ M.bag r) (ha : G.Adj x y) : L.Adj x y := by
    refine ⟨ha, hcarrier r hx, hcarrier r hy, fun h => ?_⟩
    exact ha.ne ((hone hx h.2.1).trans (hone hy h.2.2).symm)
  let N : MinorModel (railCycle t) L.coe := {
    bag r := Subtype.val ⁻¹' M.bag r
    connected r := by
      let f : G.induce (M.bag r) →g L.coe.induce (Subtype.val ⁻¹' M.bag r) :=
        ⟨fun x => ⟨⟨x.val, hcarrier r x.property⟩, x.property⟩, fun {x y} h => hsafe x.property y.property h⟩
      apply (M.connected r).map f
      rintro ⟨⟨x, _⟩, hxr⟩
      exact ⟨⟨x, hxr⟩, rfl⟩
    disjoint r s hrs := Set.disjoint_left.mpr fun _ hr hs => Set.disjoint_left.mp (M.disjoint hrs) hr hs
    contact := by
      intro r s h
      obtain ⟨x, hx, y, hy, hxy, hne⟩ := hcontact (by decide) h
      have hno {v : V} (hv : v ∈ endpoints D ρ i.castSucc) :
          v ∈ D₀.cuts.decomposition.portal (e i.castSucc) := by
        obtain ⟨r, rfl⟩ := hv
        exact (D₀.contact_mem _ (ρ r)).2
      exact ⟨⟨x, hcarrier r hx⟩, hx, ⟨y, hcarrier s hy⟩, hy,
        hxy, hcarrier r hx, hcarrier s hy, fun hp => hne.elim (fun h => h (hno hp.2.1))
          (fun h => h (hno hp.2.2))⟩ }
  exact ⟨N, fun r x hx => hrail r hx⟩

theorem root_reachable {k : ℕ} (hk : 0 < k) (r : Fin k) :
    (railCycle k).Reachable ⟨0, hk⟩ r := by
  let r₀ : Fin k := ⟨0, hk⟩
  have paths (j : ℕ) (hj : j < k) : (railCycle k).Reachable r₀ ⟨j, hj⟩ := by
    induction j with
    | zero => exact Reachable.rfl
    | succ j ih =>
      have hlt : j < k := by omega
      exact (ih hlt).trans ((show (railCycle k).Adj ⟨j, hlt⟩ ⟨j + 1, hj⟩ from
        ⟨fun h => (Nat.ne_of_lt (Nat.lt_succ_self j)) (congrArg Fin.val h), Or.inl (Or.inl rfl)⟩).reachable)
  exact paths r.val r.isLt

theorem railCycle_connected (ht : 0 < t) : (railCycle t).Connected :=
  (connected_iff_exists_forall_reachable (G := railCycle t)).mpr ⟨⟨0, ht⟩, root_reachable ht⟩

/-- The full uniquely-owned layer is connected. Off-rail components
can reach their attaching rail without using an edge in the left seam. -/
theorem layer_connected {i : Fin n} (ht : 0 < t)
    (M : MinorModel (railCycle t) (layer D ρ i).coe)
    (roots : ∀ r (x : (layer D ρ i).verts),
      x.val ∈ walkVertices (D.route i.castSucc_le_succ (ρ r)) → x ∈ M.bag r) :
    (layer D ρ i).Connected := by
  let L := layer D ρ i
  let Q := L.coe
  let u (r : Fin t) : L.verts := ⟨D.contact i.castSucc (ρ r), left_subset D ρ i ⟨r, rfl⟩⟩
  have hu (r : Fin t) : u r ∈ M.bag r :=
    roots r (u r) (D.contact_mem_route le_rfl i.castSucc_le_succ (ρ r))
  have inside (r : Fin t) {x y : L.verts} (hx : x ∈ M.bag r) (hy : y ∈ M.bag r) :
      Q.Reachable x y := by
    let inc : Q.induce (M.bag r) →g Q := ⟨Subtype.val, fun h => h⟩
    exact ((M.connected r).preconnected ⟨x, hx⟩ ⟨y, hy⟩).map inc
  have lift {r s : Fin t} (p : (railCycle t).Walk r s) : Q.Reachable (u r) (u s) := by
    induction p with
    | nil => exact Reachable.rfl
    | @cons r s t h _ ih =>
      obtain ⟨x, hx, y, hy, he⟩ := M.contact h
      exact (inside r (hu r) hx).trans (he.reachable.trans ((inside s hy (hu s)).trans ih))
  let r₀ : Fin t := ⟨0, ht⟩
  rw [L.connected_iff']
  apply (connected_iff_exists_forall_reachable (G := Q)).mpr
  refine ⟨u r₀, ?_⟩
  rintro ⟨v, hv⟩
  rcases hv with hv | hv
  · obtain ⟨r, hr⟩ := mem_iUnion.mp hv
    obtain ⟨p⟩ := root_reachable ht r
    exact (lift p).trans (inside r (hu r) (roots r _ hr))
  · obtain ⟨C, hC⟩ := mem_iUnion.mp hv
    obtain ⟨hatt, w, hw, rfl⟩ := mem_iUnion.mp hC
    obtain ⟨r, x, hx, y, hy, hxy⟩ := hatt
    let hcar (z : ↥(D.slabOffRails i.castSucc_le_succ)) (hz : z ∈ C.supp) :
        z.val ∈ L.verts :=
      D.bridge_in_advancingSection _ ρ ⟨r, x, hx, y, hy, hxy⟩ ⟨z, hz, rfl⟩
    have off (z : ↥(D.slabOffRails i.castSucc_le_succ)) :
        z.val ∉ endpoints D ρ i.castSucc := by
      rintro ⟨s, he⟩
      apply z.property.2
      exact mem_iUnion.mpr ⟨ρ s, he ▸ D.contact_mem_route le_rfl i.castSucc_le_succ (ρ s)⟩
    let inc : (G.induce (D.slabOffRails i.castSucc_le_succ)).induce C.supp →g Q :=
      ⟨fun z => ⟨z.val.val, hcar _ z.property⟩, fun {s t} h =>
        ⟨h, hcar _ s.property, hcar _ t.property, fun hn => off _ hn.2.1⟩⟩
    have hconnect : ((G.induce (D.slabOffRails i.castSucc_le_succ)).induce C.supp).Reachable
        ⟨y, hy⟩ ⟨w, hw⟩ := by
      classical
      obtain ⟨p⟩ := C.reachable_of_mem_supp hy hw
      refine ⟨p.induce C.supp (fun z hz => ?_)⟩
      exact ConnectedComponent.sound (p.takeUntil z hz).reachable.symm |>.trans hy
    have hrail : x ∈ L.verts := D.rail_in_advancingSection _ ρ r hx
    have he : Q.Adj ⟨x, hrail⟩ ⟨y.val, hcar y hy⟩ :=
      ⟨hxy.symm, hrail, hcar y hy, fun hn => off y hn.2.2⟩
    obtain ⟨p⟩ := root_reachable ht r
    exact (lift p).trans (inside r (hu r) (roots r _ hx) |>.trans
      (he.reachable.trans (hconnect.map inc)))

/-- Join the rooted, connected rail sections to their actual exterior. -/
noncomputable def cylindricalPortion {S : Set V} (hn : 0 < n) (ht : 3 ≤ t)
    (hD : D.Homogeneous) (hmoving : ∀ i, ¬ D.Stationary (ρ i)) (hS : S ⊆ D.stationaryVertices)
    (hclose : ∀ (i : Fin n) r s, D.BridgeAdjacent i.castSucc_le_succ (ρ r) s →
      s ∈ range ρ ∨ D.Stationary s)
    (hcover : ∀ (i : Fin n), D.advancingSectionStationary i.castSucc_le_succ ρ ⊆ S)
    (models : ∀ i, ∃ M : MinorModel (railCycle t) (layer D ρ i).coe,
      ∀ r (x : (layer D ρ i).verts), x.val ∈ walkVertices (D.route i.castSucc_le_succ (ρ r)) →
        x ∈ M.bag r) :
    CylindricalPortion G S n t where
  length_pos := hn
  circumference := ht
  portal j := ⟨fun r => D.contact j (ρ r), (D.contact_injective j).comp ρ.injective⟩
  disjoint_portals _ _ h := endpoints_disjoint hD hmoving h
  layer := layer D ρ
  connected i := layer_connected (by omega) (models i).choose (models i).choose_spec
  left_portal := left_subset D ρ
  right_portal := right_subset D ρ
  consecutive _ _ := carrier_inter_consecutive
  separated _ _ := carrier_disjoint_of_gap hD hmoving
  exterior := exterior D ρ S
  union_deleted := layer_belongs_to_exterior_or_core hD hmoving hn hS hclose hcover
  exterior_portals := exterior_inter hn hmoving hS
  cycle i := (models i).choose
  cycle_left i r := (models i).choose_spec r _ (D.contact_mem_route le_rfl i.castSucc_le_succ (ρ r))
  cycle_right i r := (models i).choose_spec r _ (D.contact_mem_route i.castSucc_le_succ le_rfl (ρ r))

end AdvancingSections

end Paper2
