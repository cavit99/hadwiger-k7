module

public import Paper2.CyclicLayerDrawing

/-! The cyclic branch of the bounded-treewidth argument on actual grouped sections. -/

@[expose] public section

namespace Paper2.GroupedRailSections

open SimpleGraph Set SectionRailBoundary AdvancingSections GraphMinor

variable {V : Type} [Finite V] {G : SimpleGraph V} {q n m g t : ℕ}
variable (D : GroupedRailSections G q n m g)

omit [Finite V] in
private theorem stationary_classification (r : Fin q) :
    D.fine.Stationary r ∨ ∀ j : Fin n, D.fine.contact j.castSucc r ≠ D.fine.contact j.succ r := by
  rcases D.homogeneous.stationary_or_advancing r with h | h
  · exact Or.inl (fun j => h j 0)
  · exact Or.inr h

/-- From an interval of clean cyclic sections with one flanking group
at each end, obtain the full drawn cylindrical portion in the original
host after deleting its actual stationary attachments. -/
theorem draw_cyclic_portion (disc : KNTWbdtw_2_3) (annulus : KNTWbdtw_2_4)
    (hn : 11 ≤ n) (hg : 7 ≤ g) (hguard : 1 + 2 * t ≤ g)
    (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (ht : 3 ≤ t)
    (first count : ℕ) (hfirst : 0 < first) (hcount : 0 < count) (hend : first + count < m)
    (ρ : Fin t ↪ Fin q) (hmoving : ∀ r, ¬ D.fine.Stationary (ρ r)) (j : Fin n)
    (hcycle : ∀ r s, (railCycle t).Adj r s ↔
      D.fine.BridgeAdjacent j.castSucc_le_succ (ρ r) (ρ s))
    (hclose : ∀ r s, D.fine.BridgeAdjacent j.castSucc_le_succ (ρ r) s →
      s ∈ range ρ ∨ D.fine.Stationary s)
    (htwo : ∀ i : Fin m, first ≤ i.val → i.val < first + count →
      ∀ C : D.grouped.SlabBridge i.castSucc_le_succ, (∃ r, C.attaches (ρ r)) →
        ∃ r s : Fin t, r ≠ s ∧ ∀ v : Fin t, C.attaches (ρ v) → v = r ∨ v = s)
    (htwist : ∀ i : Fin m, first ≤ i.val → i.val < first + count →
      let R := D.homogeneous.boundary ρ ρ.injective hmoving (D.increasing i.castSucc_lt_succ)
      ¬ R.HasTwist railLinearNext)
    (htunnel : ∀ i : Fin m, first ≤ i.val → i.val < first + count →
      let R := D.homogeneous.boundary ρ ρ.injective hmoving (D.increasing i.castSucc_lt_succ)
      ¬ R.HasTunnel railCyclicNext) :
    ∃ P : CylindricalPortion G (D.fine.advancingSectionStationary j.castSucc_le_succ ρ) count t,
      Nonempty (DrawnCylindricalPortion P) := by
  let group (i : Fin count) : Fin m := ⟨first + i.val, by have := i.isLt; omega⟩
  let cuts (i : Fin (count + 1)) : Fin (m + 1) := ⟨first + i.val, by have := i.isLt; omega⟩
  let E := D.cuts ∘ cuts
  have inc : StrictMono E := D.increasing.comp (fun _ _ h => Nat.add_lt_add_left h _)
  let A := D.fine.select E inc
  let S := D.fine.advancingSectionStationary j.castSucc_le_succ ρ
  have he : A.Homogeneous := D.homogeneous.select E inc
  have station (r : Fin q) : A.Stationary r ↔ D.fine.Stationary r :=
    D.fine.stationary_select_iff hcount (stationary_classification D) E inc r
  have moving (r : Fin t) : ¬ A.Stationary (ρ r) := fun hs => hmoving r ((station _).mp hs)
  have hS : S ⊆ A.stationaryVertices := by
    change S ⊆ (D.fine.select E inc).stationaryVertices
    rw [D.fine.stationaryVertices_select hcount (stationary_classification D) E inc]
    exact D.fine.advancingSectionStationary_subset _ ρ
  have adj_at {a b : Fin (n + 1)} (hab : a < b) {r s : Fin q}
      (h : D.fine.BridgeAdjacent hab.le r s) : D.fine.BridgeAdjacent j.castSucc_le_succ r s := by
    obtain ⟨p, _, _, hp⟩ := (D.fine.bridgeAdjacent_iff_exists_fine hab).mp h
    exact (D.homogeneous.bridgeAdjacent p j r s).mp hp
  have hcl (i : Fin count) (r : Fin t) (s : Fin q)
      (hadj : A.BridgeAdjacent i.castSucc_le_succ (ρ r) s) : s ∈ range ρ ∨ A.Stationary s := by
    simpa only [station] using hclose r s (adj_at (inc i.castSucc_lt_succ) hadj)
  have hScover (i : Fin count) : A.advancingSectionStationary i.castSucc_le_succ ρ ⊆ S := by
    rintro x ⟨s, hs, hx, r, hadj⟩
    have hstat := (station s).mp hs
    exact ⟨s, hstat, (hstat (E 0)).symm.trans hx, r, adj_at (inc i.castSucc_lt_succ) hadj⟩
  have models (i : Fin count) :
      ∃ M : MinorModel (railCycle t) (layer A ρ i).coe,
        ∀ r (x : (layer A ρ i).verts),
          x.val ∈ walkVertices (A.route i.castSucc_le_succ (ρ r)) → x ∈ M.bag r := by
    have hsize : (E i.castSucc).val + 1 + 2 * t ≤ (E i.succ).val := by
      change (D.cuts (cuts i.castSucc)).val + 1 + 2 * t ≤ (D.cuts (cuts i.succ)).val
      rw [D.cut_pos, D.cut_pos]
      change g * (first + i.val) + 1 + 2 * t ≤ g * (first + (i.val + 1))
      rw [← Nat.add_assoc, Nat.mul_succ]
      omega
    exact layer_rooted_cycle D.homogeneous E inc i hsize hmoving j (fun {r s} h => (hcycle r s).mp h)
  let P := cylindricalPortion hcount ht he moving hS hcl hScover models
  have draw (i : Fin count) :
      ∃ C : HP25.PlaneEmbedding G (P.layer i).verts,
        C.U ⊆ AnnulusCleanup.band ∧ ClockwiseCircleOrder 1 (C.pt ∘ P.portal i.castSucc) ∧
        ClockwiseCircleOrder 2 (C.pt ∘ P.portal i.succ) ∧
        (∀ z ∈ C.U, ‖z‖ = 1 → z ∈ range (C.pt ∘ P.portal i.castSucc)) ∧
        (∀ z ∈ C.U, ‖z‖ = 2 → z ∈ range (C.pt ∘ P.portal i.succ)) := by
    let u := group i
    have hu : first ≤ u.val := by change first ≤ first + i.val; omega
    have hv : u.val < first + count := by change first + i.val < first + count; have := i.isLt; omega
    let l : Fin (m + 1) := ⟨u.val - 1, by have := u.isLt; omega⟩
    let d : Fin (m + 1) := ⟨u.val + 2, by omega⟩
    have hla : l < u.castSucc := by change u.val - 1 < u.val; omega
    have hbd : u.succ < d := by change u.val + 1 < u.val + 2; omega
    let hab := D.increasing u.castSucc_lt_succ
    obtain ⟨lo, hi, _, _, hlen, hgap, hlast⟩ := D.flanking_intervals hla hg
    have hloc (r : Fin t) (s : Fin q) (he : D.fine.BridgeAdjacent hab.le (ρ r) s) :
        s ∈ range ρ ∨ D.fine.Stationary s := hclose r s (adj_at hab he)
    have only (r s : Fin t) (he : D.fine.BridgeAdjacent hab.le (ρ r) (ρ s)) :
        railCyclicNext r s ∨ railCyclicNext s r := ((hcycle r s).mpr (adj_at hab he)).2
    have hJ := railCycle_connected (t := t) (by omega)
    have drawings := D.homogeneous.draw_advancing_section disc annulus hn hconn hfree (by omega)
      hab (D.increasing hbd) ρ ρ.injective hmoving (railCycle t) hJ j
      (fun {r s} h => (hcycle r s).mp h) hloc (htwo u hu hv)
      (D.stable _ _ hab) lo hi hlen (fun h => hgap _ _ h) hlast (htwist u hu hv)
    obtain ⟨C⟩ := drawings.2 ht only (htunnel u hu hv)
    let F := C.clean
    refine ⟨F.drawing.embedding, F.drawing.contained, F.drawing.inner_order,
      F.drawing.outer_order, ?_, ?_⟩
    · intro z hz h
      exact F.left_only ▸ ⟨hz, h⟩
    · intro z hz h
      exact F.right_only ▸ ⟨hz, h⟩
  obtain ⟨F⟩ := register_cylindrical_portion P
    (fun _ _ _ _ hi hj => layer_edge_owner he moving hi hj) draw
  exact ⟨P, ⟨F.glue⟩⟩


/-- The trimmed clean interval is long enough for the drawn-cylinder
theorem, with the actual stationary attachment set deleted. -/
theorem two_apex_of_cyclic_portion (close : DrawnCylinderConclusion)
    (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G) {w count : ℕ}
    (hqw : q ≤ w) (htw : t ≤ w) (hcount : cleanSectionCount w - 2 ≤ count)
    (ρ : Fin t ↪ Fin q) (j : Fin n)
    (draw : ∃ P : CylindricalPortion G (D.fine.advancingSectionStationary j.castSucc_le_succ ρ) count t,
      Nonempty (DrawnCylindricalPortion P)) :
    IsTwoApex G := by
  let S := D.fine.advancingSectionStationary j.castSucc_le_succ ρ
  have hs : S.ncard ≤ q := by
    have hsub : S ⊆ range (D.fine.contact 0) := by
      rintro x ⟨r, _, rfl, _⟩
      exact ⟨r, rfl⟩
    calc
      S.ncard ≤ (range (D.fine.contact 0)).ncard := ncard_le_ncard hsub
      _ = q := by simp [ncard_range_of_injective (D.fine.contact_injective 0)]
  obtain ⟨P, F⟩ := draw
  exact close G S count t hconn hfree
    ((drawnCylinder_length_le_clean (hs.trans hqw) htw).trans hcount) P F

end Paper2.GroupedRailSections
