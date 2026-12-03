module

public import Paper2.KNTWSections

/-! Locality of bridge obstructions across consecutive rail sections. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set SectionRailBoundary

variable {V : Type} {G : SimpleGraph V} {q n k : ℕ}

namespace RailDecomp

variable (D : RailDecomp G q (n + 1)) (ρ : Fin k → Fin q)

theorem support_in_advancing_section {a b : Fin (n + 1)} (hab : a ≤ b)
    {r s : Fin k} {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hu : u ∈ walkVertices (D.route hab (ρ r))) (hv : v ∈ walkVertices (D.route hab (ρ s)))
    (hslab : walkVertices p ⊆ D.cuts.slab a b)
    (hoff : ∀ ⦃x⦄, x ∈ walkVertices p → x ≠ u → x ≠ v → x ∉ D.slabRails hab) :
    walkVertices p ⊆ D.advancingSectionVertices hab ρ := by
  intro x hx
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  by_cases hi0 : i = 0
  · exact D.rail_in_advancingSection hab ρ r (by simpa [hi0] using hu)
  by_cases hil : i = p.length
  · exact D.rail_in_advancingSection hab ρ s (by simpa only [hil, Walk.getVert_length] using hv)
  have hlen : 1 < p.length := by omega
  have off_at (j : ℕ) (hj : 0 < j) (hjl : j < p.length) :
      p.getVert j ∈ D.slabOffRails hab :=
    ⟨hslab (p.getVert_mem_support j), hoff (p.getVert_mem_support j)
      (fun h => hj.ne' ((hp.getVert_eq_start_iff hjl.le).mp h))
      (fun h => hjl.ne ((hp.getVert_eq_end_iff hjl.le).mp h))⟩
  let x' (j : ℕ) (hj : 0 < j) (hjl : j < p.length) : ↥(D.slabOffRails hab) :=
    ⟨p.getVert j, off_at j hj hjl⟩
  let z := x' 1 (by decide) hlen
  let C : D.SlabBridge hab := (G.induce (D.slabOffRails hab)).connectedComponentMk z
  have hz : z ∈ C.supp := ConnectedComponent.connectedComponentMk_mem
  have attaches : C.attaches (ρ r) :=
    ⟨u, hu, z, hz, by
      simpa [z, x'] using (p.adj_getVert_succ (i := 0) (by omega)).symm⟩
  have member (j : ℕ) (hj : 0 < j) (hjl : j < p.length) : x' j hj hjl ∈ C.supp := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : j = 0
      · subst j
        exact hz
      · have hjp : 0 < j := Nat.pos_of_ne_zero h
        have hpl : j < p.length := by omega
        exact C.mem_supp_of_adj_mem_supp (ih hjp hpl) (p.adj_getVert_succ hpl)
  let y := x' i (by omega) (by omega)
  exact D.bridge_in_advancingSection hab ρ ⟨r, attaches⟩ ⟨y, member i (by omega) (by omega), rfl⟩

variable {a b : Fin (n + 1)} (hab : a < b) (hρ : Function.Injective ρ)
variable (hadv : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))

/-- Every rail path in an amalgamated section belongs to a constituent
section, including paths whose two ends are on the same rail. -/
theorem sectionRailPath_local {r s : Fin k}
    (P : (D.asSectionRailBoundary hab.le ρ hρ hadv).RailPath r s) :
    ∃ i : Fin n, a ≤ i.castSucc ∧ i.succ ≤ b ∧
      walkVertices P.walk ⊆ D.cuts.slab i.castSucc i.succ ∧
      P.start ∈ walkVertices (D.route (Fin.castSucc_le_succ i) (ρ r)) ∧
      P.finish ∈ walkVertices (D.route (Fin.castSucc_le_succ i) (ρ s)) := by
  let p := P.walk
  let u := P.start
  let v := P.finish
  have hlen : 0 < p.length := Walk.not_nil_iff_lt_length.mp (fun h => P.nontrivial h.eq)
  have hslab := P.in_section.trans (D.advancingSectionVertices_within hab.le ρ)
  have hoff {x : V} (hx : x ∈ walkVertices p) (hxu : x ≠ u) (hxv : x ≠ v) :
      x ∉ D.slabRails hab.le := by
    intro hxR
    obtain ⟨j, hj⟩ := D.rail_mem_of_advancingSection hab.le ρ (P.in_section hx) hxR
    exact P.off_rails hx hxu hxv (mem_iUnion.mpr ⟨j, hj⟩)
  obtain ⟨i, ha, hb, h₀, h₁⟩ := D.cuts.edge_in_fine_slab hab
    (hslab (p.getVert_mem_support 0)) (hslab (p.getVert_mem_support 1))
    (p.adj_getVert_succ (i := 0) hlen)
  have inside (j : ℕ) (hj : j ≤ p.length) : p.getVert j ∈ D.cuts.slab i.castSucc i.succ := by
    induction j with
    | zero => exact h₀
    | succ j ih =>
      by_cases hj0 : j = 0
      · subst j
        exact h₁
      have hjl : j < p.length := by omega
      have ho := hoff (p.getVert_mem_support j)
        (fun he => hj0 ((P.path.getVert_eq_start_iff hjl.le).mp he))
        (fun he => hjl.ne ((P.path.getVert_eq_end_iff hjl.le).mp he))
      exact D.cuts.slab_contains_neighbour (ih hjl.le)
        (fun h => ho (D.slabRails_contains_portal hab.le ha (i.castSucc_le_succ.trans hb) h))
        (fun h => ho (D.slabRails_contains_portal hab.le (ha.trans i.castSucc_le_succ) hb h))
        (p.adj_getVert_succ hjl)
  have hsub : walkVertices p ⊆ D.cuts.slab i.castSucc i.succ := by
    intro x hx
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    exact inside j hj
  refine ⟨i, ha, hb, hsub, ?_, ?_⟩
  · change P.start ∈ {x | x ∈ (D.route i.castSucc_le_succ (ρ r)).support}
    rw [← D.route_support_restrict hab.le i.castSucc_le_succ ha hb (ρ r)]
    exact ⟨P.start_rail, hsub p.start_mem_support⟩
  · change P.finish ∈ {x | x ∈ (D.route i.castSucc_le_succ (ρ s)).support}
    rw [← D.route_support_restrict hab.le i.castSucc_le_succ ha hb (ρ s)]
    exact ⟨P.finish_rail, hsub p.end_mem_support⟩

/-- A local occurrence of the very same walk and endpoints. -/
def sectionRailPath_restrict {c d : Fin (n + 1)} (hcd : c ≤ d) {r s : Fin k}
    (hadv' : ∀ i, D.contact c (ρ i) ≠ D.contact d (ρ i))
    (P : (D.asSectionRailBoundary hab.le ρ hρ hadv).RailPath r s)
    (hslab : walkVertices P.walk ⊆ D.cuts.slab c d)
    (hu : P.start ∈ walkVertices (D.route hcd (ρ r)))
    (hv : P.finish ∈ walkVertices (D.route hcd (ρ s)))
    (hc : a ≤ c) (hd : d ≤ b) :
    (D.asSectionRailBoundary hcd ρ hρ hadv').RailPath r s := by
  have hoff {x : V} (hx : x ∈ walkVertices P.walk) (hxu : x ≠ P.start) (hxv : x ≠ P.finish) :
      x ∉ D.slabRails hcd := by
    intro hxR
    obtain ⟨t, ht⟩ := mem_iUnion.mp hxR
    have hw := D.route_support_mono hab.le hcd hc hd t ht
    obtain ⟨j, hj⟩ := D.rail_mem_of_advancingSection hab.le ρ (P.in_section hx)
      (mem_iUnion.mpr ⟨t, hw⟩)
    exact P.off_rails hx hxu hxv (mem_iUnion.mpr ⟨j, hj⟩)
  exact {
    start := P.start
    finish := P.finish
    walk := P.walk
    path := P.path
    nontrivial := P.nontrivial
    start_rail := hu
    finish_rail := hv
    in_section := D.support_in_advancing_section ρ hcd P.walk P.path hu hv hslab (fun _ => hoff)
    off_rails := fun _ hx hu hv hr => hoff hx hu hv (by
      obtain ⟨j, hj⟩ := mem_iUnion.mp hr
      exact mem_iUnion.mpr ⟨ρ j, hj⟩) }

end RailDecomp


namespace RailDecomp

variable (D : RailDecomp G q (n + 1))

noncomputable abbrev vertexPosition (r : Fin q) (x : V) : ℕ := by
  classical
  exact (D.rail r).walk.support.idxOf x

theorem vertexPosition_bounds {a b : Fin (n + 1)} (hab : a ≤ b) (r : Fin q) {x : V}
    (hx : x ∈ walkVertices (D.route hab r)) :
    D.position r a ≤ D.vertexPosition r x ∧ D.vertexPosition r x ≤ D.position r b ∧
      (D.rail r).walk.getVert (D.vertexPosition r x) = x := by
  classical
  obtain ⟨i, he, ha, hb⟩ := D.route_vertex_position hab r hx
  have hv := D.route_support hab r hx
  have hlen : D.vertexPosition r x ≤ (D.rail r).walk.length := by
    have h := List.idxOf_lt_length_of_mem hv
    rwa [Walk.length_support, Nat.lt_succ_iff] at h
  have hvx := (D.rail r).walk.getVert_support_idxOf hv
  have h := (D.rail r).isPath.getVert_injOn hlen (hb.trans (D.position_le_length r b))
    (hvx.trans he.symm)
  exact ⟨h ▸ ha, h ▸ hb, hvx⟩

/-- On a fixed rail, vertices in strictly later fine sections have
position at least as large as vertices in earlier sections. -/
theorem vertexPosition_section_order {i j : Fin n} (hij : i < j) (r : Fin q) {x y : V}
    (hx : x ∈ walkVertices (D.route i.castSucc_le_succ r))
    (hy : y ∈ walkVertices (D.route j.castSucc_le_succ r)) :
    D.vertexPosition r x ≤ D.vertexPosition r y := by
  classical
  have hi := (D.vertexPosition_bounds i.castSucc_le_succ r hx).2.1
  have hj := (D.vertexPosition_bounds j.castSucc_le_succ r hy).1
  exact hi.trans ((D.ordered r (show i.succ ≤ j.castSucc from hij)).trans hj)

/-- The order of two vertices on a slab rail agrees with their order
on the full rail. -/
theorem before_iff_vertexPosition {a b : Fin (n + 1)} (hab : a ≤ b)
    (ρ : Fin k → Fin q) (hρ : Function.Injective ρ) (hadv) (r : Fin k) {x y : V}
    (hx : x ∈ walkVertices (D.route hab (ρ r))) (hy : y ∈ walkVertices (D.route hab (ρ r))) :
    (D.asSectionRailBoundary hab ρ hρ hadv).Before r x y ↔
      D.vertexPosition (ρ r) x < D.vertexPosition (ρ r) y := by
  classical
  let s := ρ r
  let p := D.route hab s
  obtain ⟨hxa, hxb, hxv⟩ := D.vertexPosition_bounds hab s hx
  obtain ⟨hya, hyb, hyv⟩ := D.vertexPosition_bounds hab s hy
  have hbound : p.length = D.position s b - D.position s a := D.route_length hab s
  have hpos (j : ℕ) (hj : j ≤ p.length) :
      D.position s a + j ≤ D.position s b := by
    have := D.ordered s hab
    omega
  have hsame {j : ℕ} (hj : j ≤ p.length) {z : V}
      (hz : p.getVert j = z) (hl : D.vertexPosition s z ≤ D.position s b)
      (he : (D.rail s).walk.getVert (D.vertexPosition s z) = z) :
      D.position s a + j = D.vertexPosition s z :=
    (D.rail s).isPath.getVert_injOn ((hpos j hj).trans (D.position_le_length s b))
      (hl.trans (D.position_le_length s b))
      ((D.route_getVert hab s (hbound ▸ hj)).symm.trans (hz.trans he.symm))
  constructor
  · rintro ⟨i, j, hij, hj, hiX, hjY⟩
    have h1 := hsame (hij.le.trans hj) hiX hxb hxv
    have h2 := hsame hj hjY hyb hyv
    change D.vertexPosition s x < D.vertexPosition s y
    omega
  · intro hxy
    change D.vertexPosition s x < D.vertexPosition s y at hxy
    let i := D.vertexPosition s x - D.position s a
    let j := D.vertexPosition s y - D.position s a
    have hle : j ≤ p.length := by omega
    refine ⟨i, j, by omega, hle, ?_, ?_⟩
    · change p.getVert i = x
      rw [D.route_getVert hab s (by omega), Nat.add_sub_of_le hxa]
      exact hxv
    · change p.getVert j = y
      rw [D.route_getVert hab s (by omega), Nat.add_sub_of_le hya]
      exact hyv

end RailDecomp


namespace RailDecomp

variable {D : RailDecomp G q (n + 1)} (hD : D.Homogeneous)
variable (ρ : Fin k → Fin q) (hρ : Function.Injective ρ) (hmoving : ∀ i, ¬ D.Stationary (ρ i))

/-- A selected moving component with its actual rails in a slab. -/
noncomputable def Homogeneous.boundary {a b : Fin (n + 1)} (hab : a < b) :
    SectionRailBoundary G k :=
  D.asSectionRailBoundary hab.le ρ hρ (fun i => neq_of_not_stationary hD hab (hmoving i))

/-- The crossed order forces the two bridge paths to occur in the same
section. No separation or disjointness hypothesis is placed on the
outermost portal vertices. -/
theorem Homogeneous.twist_local {a b : Fin (n + 1)} (hab : a < b)
    (next : Fin k → Fin k → Prop)
    (H : (hD.boundary ρ hρ hmoving hab).HasTwist next) :
    ∃ i : Fin n, a ≤ i.castSucc ∧ i.succ ≤ b ∧
      (hD.boundary ρ hρ hmoving i.castSucc_lt_succ).HasTwist next := by
  let R := hD.boundary ρ hρ hmoving hab
  obtain ⟨r, s, hrs, P, Q, hPQ, hbefore, hafter⟩ := H
  obtain ⟨i, hiA, hiB, hiP, hiL, hiR⟩ := D.sectionRailPath_local ρ hab hρ _ P
  obtain ⟨j, hjA, hjB, hjQ, hjL, hjR⟩ := D.sectionRailPath_local ρ hab hρ _ Q
  have hLR := (D.before_iff_vertexPosition hab.le ρ hρ _ r P.start_rail Q.start_rail).mp hbefore
  have hRL := (D.before_iff_vertexPosition hab.le ρ hρ _ s Q.finish_rail P.finish_rail).mp hafter
  have hij : i = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (not_lt_of_ge (D.vertexPosition_section_order h (ρ s) hiR hjR)) hRL
    · exact (not_lt_of_ge (D.vertexPosition_section_order h (ρ r) hjL hiL)) hLR
  subst j
  let A := D.sectionRailPath_restrict ρ hab hρ _ i.castSucc_le_succ
    (fun t => neq_of_not_stationary hD i.castSucc_lt_succ (hmoving t)) P hiP hiL hiR hiA hiB
  let B := D.sectionRailPath_restrict ρ hab hρ _ i.castSucc_le_succ
    (fun t => neq_of_not_stationary hD i.castSucc_lt_succ (hmoving t)) Q hjQ hjL hjR hiA hiB
  exact ⟨i, hiA, hiB, r, s, hrs, A, B, hPQ,
    (D.before_iff_vertexPosition i.castSucc_le_succ ρ hρ _ r hiL hjL).mpr hLR,
    (D.before_iff_vertexPosition i.castSucc_le_succ ρ hρ _ s hjR hiR).mpr hRL⟩

/-- A middle contact strictly between two vertices in one section
cannot have its bridge allocated to a different section. -/
theorem same_index_of_between {D : RailDecomp G q (n + 1)} {i j : Fin n}
    (r : Fin q) {u v w : V}
    (hu : u ∈ walkVertices (D.route i.castSucc_le_succ r))
    (hv : v ∈ walkVertices (D.route j.castSucc_le_succ r))
    (hw : w ∈ walkVertices (D.route i.castSucc_le_succ r))
    (hleft : D.vertexPosition r u < D.vertexPosition r v)
    (hright : D.vertexPosition r v < D.vertexPosition r w) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (not_lt_of_ge (D.vertexPosition_section_order h r hw hv)) hright
  · exact (not_lt_of_ge (D.vertexPosition_section_order h r hv hu)) hleft

/-- All three paths of a tunnel occur in one constituent section,
because both links start strictly inside the bypassed rail interval. -/
theorem Homogeneous.tunnel_local {a b : Fin (n + 1)} (hab : a < b)
    (next : Fin k → Fin k → Prop)
    (H : (hD.boundary ρ hρ hmoving hab).HasTunnel next) :
    ∃ i : Fin n, a ≤ i.castSucc ∧ i.succ ≤ b ∧
      (hD.boundary ρ hρ hmoving i.castSucc_lt_succ).HasTunnel next := by
  let R := hD.boundary ρ hρ hmoving hab
  obtain ⟨l, r, s, hlr, hrs, P, Q, T, beforeQ, afterQ, beforeT, afterT,
    hPQ, hPT, hQT⟩ := H
  obtain ⟨i, hiA, hiB, hiP, hiL, hiR⟩ := D.sectionRailPath_local ρ hab hρ _ P
  obtain ⟨j, hjA, hjB, hjQ, hjL, hjR⟩ := D.sectionRailPath_local ρ hab hρ _ Q
  obtain ⟨k₀, hkA, hkB, hkT, hkL, hkR⟩ := D.sectionRailPath_local ρ hab hρ _ T
  have hLQ := (D.before_iff_vertexPosition hab.le ρ hρ _ r P.start_rail Q.start_rail).mp beforeQ
  have hRQ := (D.before_iff_vertexPosition hab.le ρ hρ _ r Q.start_rail P.finish_rail).mp afterQ
  have hLT := (D.before_iff_vertexPosition hab.le ρ hρ _ r P.start_rail T.start_rail).mp beforeT
  have hRT := (D.before_iff_vertexPosition hab.le ρ hρ _ r T.start_rail P.finish_rail).mp afterT
  have hij := same_index_of_between (ρ r) hiL hjL hiR hLQ hRQ
  have hik := same_index_of_between (ρ r) hiL hkL hiR hLT hRT
  subst j
  subst k₀
  let A := D.sectionRailPath_restrict ρ hab hρ _ i.castSucc_le_succ
    (fun t => neq_of_not_stationary hD i.castSucc_lt_succ (hmoving t)) P hiP hiL hiR hiA hiB
  let B := D.sectionRailPath_restrict ρ hab hρ _ i.castSucc_le_succ
    (fun t => neq_of_not_stationary hD i.castSucc_lt_succ (hmoving t)) Q hjQ hjL hjR hiA hiB
  let C := D.sectionRailPath_restrict ρ hab hρ _ i.castSucc_le_succ
    (fun t => neq_of_not_stationary hD i.castSucc_lt_succ (hmoving t)) T hkT hkL hkR hiA hiB
  exact ⟨i, hiA, hiB, l, r, s, hlr, hrs, A, B, C,
    (D.before_iff_vertexPosition i.castSucc_le_succ ρ hρ _ r hiL hjL).mpr hLQ,
    (D.before_iff_vertexPosition i.castSucc_le_succ ρ hρ _ r hjL hiR).mpr hRQ,
    (D.before_iff_vertexPosition i.castSucc_le_succ ρ hρ _ r hiL hkL).mpr hLT,
    (D.before_iff_vertexPosition i.castSucc_le_succ ρ hρ _ r hkL hiR).mpr hRT,
    hPQ, hPT, fun _ hx hy => hQT hx hy⟩

end RailDecomp


namespace RailDecomp

variable {D : RailDecomp G q (n + 1)}

/-- An off-rail component with a rail attachment is contained in a
constituent section. All of its attachments remain attached locally. -/
theorem slabBridge_local {a b : Fin (n + 1)} (hab : a < b) (C : D.SlabBridge hab.le)
    (hC : ∃ r, C.attaches r) :
    ∃ i : Fin n, a ≤ i.castSucc ∧ i.succ ≤ b ∧
      ∃ B : D.SlabBridge i.castSucc_le_succ, ∀ r, C.attaches r → B.attaches r := by
  obtain ⟨r, x, hx, u, hu, e⟩ := hC
  obtain ⟨i, ha, hb, hui, _⟩ := D.cuts.edge_in_fine_slab hab
    u.property.1 (D.route_in_slab hab.le r hx) e
  have inSlab {v : ↥(D.slabOffRails hab.le)} (hv : v ∈ C.supp) :
      v.val ∈ D.cuts.slab i.castSucc i.succ := by
    let H := G.induce (D.slabOffRails hab.le)
    have stay {y z : ↥(D.slabOffRails hab.le)} (p : H.Walk y z) :
        y.val ∈ D.cuts.slab i.castSucc i.succ → z.val ∈ D.cuts.slab i.castSucc i.succ := by
      induction p with
      | nil => exact id
      | @cons y z w he _ ih =>
        intro hy
        exact ih (D.cuts.slab_contains_neighbour hy
          (fun h => y.property.2 (D.slabRails_contains_portal hab.le ha (i.castSucc_le_succ.trans hb) h))
          (fun h => y.property.2 (D.slabRails_contains_portal hab.le (ha.trans i.castSucc_le_succ) hb h)) he)
    obtain ⟨p⟩ := C.reachable_of_mem_supp hu hv
    exact stay p hui
  have offLocal {y : ↥(D.slabOffRails hab.le)} :
      y.val ∉ D.slabRails i.castSucc_le_succ := by
    intro hy
    obtain ⟨r, hr⟩ := mem_iUnion.mp hy
    exact y.property.2 (mem_iUnion.mpr ⟨r, D.route_support_mono hab.le i.castSucc_le_succ ha hb r hr⟩)
  let f : C.toSimpleGraph →g G.induce (D.slabOffRails i.castSucc_le_succ) :=
    ⟨fun y => ⟨y.val.val, inSlab y.property, offLocal⟩, fun h => h⟩
  let root : ↥C.supp := ⟨u, hu⟩
  let B : D.SlabBridge i.castSucc_le_succ := (G.induce (D.slabOffRails i.castSucc_le_succ)).connectedComponentMk (f root)
  refine ⟨i, ha, hb, B, ?_⟩
  intro s hs
  obtain ⟨y, hy, v, hv, he⟩ := hs
  let V' : ↥C.supp := ⟨v, hv⟩
  have hvB : f V' ∈ B.supp :=
    ConnectedComponent.sound ((C.connected_toSimpleGraph.preconnected V' root).map f)
  have hyS : y ∈ D.cuts.slab i.castSucc i.succ :=
    D.cuts.slab_contains_neighbour (inSlab hv)
      (fun h => v.property.2 (D.slabRails_contains_portal hab.le ha (i.castSucc_le_succ.trans hb) h))
      (fun h => v.property.2 (D.slabRails_contains_portal hab.le (ha.trans i.castSucc_le_succ) hb h)) he
  refine ⟨y, ?_, f V', hvB, he⟩
  change y ∈ {z | z ∈ (D.route i.castSucc_le_succ s).support}
  rw [← D.route_support_restrict hab.le i.castSucc_le_succ ha hb s]
  exact ⟨hy, hyS⟩

/-- The two-rail attachment condition persists on the full interval of
clean sections. -/
theorem two_rails_of_local {a b : Fin (n + 1)} (hab : a < b) (ρ : Fin k → Fin q)
    (htwo : ∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b →
      ∀ C : D.SlabBridge i.castSucc_le_succ, (∃ r, C.attaches (ρ r)) →
        ∃ r s : Fin k, r ≠ s ∧ ∀ t : Fin k, C.attaches (ρ t) → t = r ∨ t = s)
    (C : D.SlabBridge hab.le) (hC : ∃ r, C.attaches (ρ r)) :
    ∃ i j : Fin k, i ≠ j ∧ ∀ r : Fin k, C.attaches (ρ r) → r = i ∨ r = j := by
  obtain ⟨r, hr⟩ := hC
  obtain ⟨i, ha, hb, B, hB⟩ := slabBridge_local hab C ⟨ρ r, hr⟩
  obtain ⟨s, t, hst, h⟩ := htwo i ha hb B ⟨r, hB (ρ r) hr⟩
  exact ⟨s, t, hst, fun w hw => h w (hB (ρ w) hw)⟩

end RailDecomp

end Paper2
