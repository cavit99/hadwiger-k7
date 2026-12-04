module

public import Paper2.ComponentStationary
public import Paper2.NormalisedRailDecomp

/-! The disc and cylinder alternatives of KNTWbdtw, Lemmas 2.3–2.4. -/

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

/-- Points in clockwise cyclic order on a circle of radius `r`.
All lifted angles are in one turn, with no distinguished starting point. -/
def ClockwiseCircleOrder {m : ℕ} (r : ℝ) (p : Fin m → ℂ) : Prop :=
  ∃ θ : Fin m → ℝ, StrictMono θ ∧
    (∀ i j, θ i < θ j + 2 * Real.pi) ∧
    ∀ i, p i = (r : ℂ) * Complex.exp (-(θ i : ℂ) * Complex.I)

namespace SectionRailBoundary

variable (R : SectionRailBoundary G k)

def discBoundary (a : Fin (k + k)) : V :=
  (finSumFinEquiv.symm a).elim R.left (R.right ∘ Fin.rev)

/-- The drawn vertices and the full drawn edges of a selected rail. -/
def railImage (E : HP25.PlaneEmbedding G R.vertices) (i : Fin k) : Set ℂ :=
  E.pt '' R.rail i ∪
    ⋃ j : Fin (R.walk i).length,
      E.line ((R.walk i).getVert j.val) ((R.walk i).getVert (j.val + 1))

/-- A drawing in the closed unit disc with the required boundary order.
All edges of the first and last rails run along the boundary. -/
structure DiscDrawing where
  embedding : HP25.PlaneEmbedding G R.vertices
  contained : embedding.U ⊆ {z : ℂ | ‖z‖ ≤ 1}
  boundary_order : ClockwiseCircleOrder 1 (embedding.pt ∘ R.discBoundary)
  long_sides : ∀ i : Fin k, (i.val = 0 ∨ i.val + 1 = k) →
    R.railImage embedding i ⊆ {z : ℂ | ‖z‖ = 1}

/-- A drawing in a closed plane annulus. Both indexed portals are
clockwise in plane coordinates. Lemma 2.4 lists the outer portal in
reverse order because its clockwise convention is measured in the
outer complementary disc on the sphere, which contains infinity. -/
structure CylinderDrawing where
  embedding : HP25.PlaneEmbedding G R.vertices
  contained : embedding.U ⊆ {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}
  inner_order : ClockwiseCircleOrder 1 (embedding.pt ∘ R.left)
  outer_order : ClockwiseCircleOrder 2 (embedding.pt ∘ R.right)

def inducedLeft (i : Fin k) : R.vertices := ⟨R.left i, R.within i (R.left_mem_rail i)⟩

def inducedRight (i : Fin k) : R.vertices := ⟨R.right i, R.within i (R.right_mem_rail i)⟩

/-- The identical rail paths, living in the actual induced section graph. -/
def inducedLinkage : RailLinkage (G.induce R.vertices) R.inducedLeft R.inducedRight where
  path := fun i => (R.walk i).induce R.vertices (fun _ hx => R.within i hx)
  isPath := by
    intro i
    apply Walk.IsPath.of_map (f := (Embedding.induce R.vertices).toHom)
    exact (Walk.map_induce (s := R.vertices) (R.walk i)
      (fun _ hx => R.within i (show _ ∈ R.rail i from hx))).symm ▸ R.path i
  advances := fun i h => R.advances i (congrArg Subtype.val h)
  disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have lift (i : Fin k) (hx : x ∈ ((R.walk i).induce R.vertices (fun _ hx => R.within i hx)).support) :
        x.val ∈ (R.walk i).support := by
      rw [Walk.support_induce, List.mem_attachWith] at hx
      exact hx
    exact Set.disjoint_left.mp (R.disjoint hij) (lift i hxi) (lift j hxj)

/-- The no-small-cut hypothesis in the two drawing lemmas. Portal
vertices may themselves be deleted. -/
def PortalFourConnected : Prop :=
  ∀ (Z : Set V), Z ⊆ R.vertices → Z.ncard ≤ 3 →
    ∀ C : (G.induce (R.vertices \ Z)).ConnectedComponent, ∃ v ∈ C.supp, v.val ∈ R.portals

/-- A nontrivial path joining the indicated rails, with no other rail
vertices in its interior. The path belongs to the section. -/
structure RailPath (i j : Fin k) where
  start : V
  finish : V
  walk : G.Walk start finish
  path : walk.IsPath
  nontrivial : start ≠ finish
  start_rail : start ∈ R.rail i
  finish_rail : finish ∈ R.rail j
  in_section : walkVertices walk ⊆ R.vertices
  off_rails : ∀ ⦃x⦄, x ∈ walkVertices walk → x ≠ start → x ≠ finish → x ∉ R.rails

/-- Increasing occurrence along a rail, allowing either contact to be the
corresponding endpoint of the rail. -/
def Before (i : Fin k) (x y : V) : Prop :=
  ∃ a b : ℕ, a < b ∧ b ≤ (R.walk i).length ∧
    (R.walk i).getVert a = x ∧ (R.walk i).getVert b = y

def railLinearNext (i j : Fin k) : Prop := i.val + 1 = j.val

def railCyclicNext (i j : Fin k) : Prop := railLinearNext i j ∨ (i.val + 1 = k ∧ j.val = 0)

/-- The jump alternative, with consecutiveness given by `next`. -/
def HasJump (next : Fin k → Fin k → Prop) : Prop :=
  ∃ i j : Fin k, i ≠ j ∧ ¬ next i j ∧ ¬ next j i ∧ Nonempty (R.RailPath i j)

/-- Two disjoint rail paths whose endpoint orders are reversed. -/
def HasTwist (next : Fin k → Fin k → Prop) : Prop :=
  ∃ (i j : Fin k) (_ : next i j) (P Q : R.RailPath i j),
    Disjoint (walkVertices P.walk) (walkVertices Q.walk) ∧
    R.Before i P.start Q.start ∧ R.Before j Q.finish P.finish

/-- A bypass on the middle rail, with both adjacent rail paths attached
strictly inside the bypassed interval. They may share their middle-rail
start, which is their only permitted intersection. -/
def HasTunnel (next : Fin k → Fin k → Prop) : Prop :=
  ∃ (l i r : Fin k) (_ : next l i) (_ : next i r)
    (P : R.RailPath i i) (Q : R.RailPath i l) (T : R.RailPath i r),
      R.Before i P.start Q.start ∧ R.Before i Q.start P.finish ∧
      R.Before i P.start T.start ∧ R.Before i T.start P.finish ∧
      Disjoint (walkVertices P.walk) (walkVertices Q.walk) ∧
      Disjoint (walkVertices P.walk) (walkVertices T.walk) ∧
      ∀ ⦃x⦄, x ∈ walkVertices Q.walk → x ∈ walkVertices T.walk → x = Q.start ∧ x = T.start

/-- A nontrivial bridge component off the rails touches a given rail. -/
def OffRailAttaches (C : (G.induce (R.vertices \ R.rails)).ConnectedComponent) (i : Fin k) : Prop :=
  ∃ x ∈ R.rail i, ∃ y ∈ C.supp, G.Adj y.val x

/-- A single-edge bridge cannot meet three rails, so this test is
equivalent to testing every bridge. -/
def NoTripleBridge : Prop :=
  ∀ (C : (G.induce (R.vertices \ R.rails)).ConnectedComponent)
    (i j l : Fin k), i ≠ j → i ≠ l → j ≠ l →
    R.OffRailAttaches C i → R.OffRailAttaches C j → R.OffRailAttaches C l → False

end SectionRailBoundary

open SectionRailBoundary (railLinearNext railCyclicNext)

/-- Kawarabayashi–Norine–Thomas–Wollan, Lemma 2.3, in positive-disjunction
form. Their negative drawing hypothesis is moved to the conclusion. -/
def KNTWbdtw_2_3 : Prop :=
  ∀ {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ} (R : SectionRailBoundary G k),
    1 ≤ k → R.inducedLinkage.StableBridges → R.PortalFourConnected →
    Nonempty R.DiscDrawing ∨ R.HasJump railLinearNext ∨
      R.HasTwist railLinearNext ∨ R.HasTunnel railLinearNext

/-- Kawarabayashi–Norine–Thomas–Wollan, Lemma 2.4, with the indexing in
alternative (ii) corrected to include twists between the last and first
rails. The extra no-triple hypothesis applies at width three. -/
def KNTWbdtw_2_4 : Prop :=
  ∀ {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ} (R : SectionRailBoundary G k),
    3 ≤ k → R.inducedLinkage.StableBridges → R.PortalFourConnected →
    (k = 3 → R.NoTripleBridge) →
    Nonempty R.CylinderDrawing ∨ R.HasJump railCyclicNext ∨
      R.HasTwist railCyclicNext ∨ R.HasTunnel railCyclicNext

namespace SectionRailBoundary

variable [Finite V] (R : SectionRailBoundary G k)

theorem disc_of_no_obstructions (input : KNTWbdtw_2_3) (hk : 1 ≤ k)
    (stable : R.inducedLinkage.StableBridges) (hconn : R.PortalFourConnected)
    (noJump : ¬ R.HasJump railLinearNext) (noTwist : ¬ R.HasTwist railLinearNext)
    (noTunnel : ¬ R.HasTunnel railLinearNext) : Nonempty R.DiscDrawing := by
  rcases input R hk stable hconn with h | h | h | h
  · exact h
  · exact (noJump h).elim
  · exact (noTwist h).elim
  · exact (noTunnel h).elim

theorem cylinder_of_no_obstructions (input : KNTWbdtw_2_4) (hk : 3 ≤ k)
    (stable : R.inducedLinkage.StableBridges) (hconn : R.PortalFourConnected)
    (noTriple : k = 3 → R.NoTripleBridge)
    (noJump : ¬ R.HasJump railCyclicNext) (noTwist : ¬ R.HasTwist railCyclicNext)
    (noTunnel : ¬ R.HasTunnel railCyclicNext) : Nonempty R.CylinderDrawing := by
  rcases input R hk stable hconn noTriple with h | h | h | h
  · exact h
  · exact (noJump h).elim
  · exact (noTwist h).elim
  · exact (noTunnel h).elim

end SectionRailBoundary



theorem SectionBridgeBoundary.no_triple_bridge {R : SectionRailBoundary G k}
    (B : SectionBridgeBoundary R) : R.NoTripleBridge := by
  intro C i j l hij hil hjl hi hj hl
  obtain ⟨r, s, _, hs⟩ := B.two_rails C
  have placement {t : Fin k} (ht : R.OffRailAttaches C t) : t = r ∨ t = s := by
    obtain ⟨x, hx, y, hy, hadj⟩ := ht
    rcases hs hy (R.rail_subset_rails t hx) hadj with h | h
    · left
      by_contra hn
      exact Set.disjoint_left.mp (R.disjoint hn) hx h
    · right
      by_contra hn
      exact Set.disjoint_left.mp (R.disjoint hn) hx h
  rcases placement hi with hi | hi <;> rcases placement hj with hj | hj <;> rcases placement hl with hl | hl
  all_goals first
    | exact hij (hi.trans hj.symm)
    | exact hil (hi.trans hl.symm)
    | exact hjl (hj.trans hl.symm)

namespace RailDecomp

variable {q n : ℕ} (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)} (hab : a ≤ b)
variable (ρ : Fin k → Fin q) (hρ : Function.Injective ρ)
variable (hadv : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))

/-- Every path appearing in an obstruction of the selected section is a
genuine bridge path in the full common slab, when its rail ends differ. -/
theorem railPath_bridgeAdjacent {i j : Fin k} (hij : i ≠ j)
    (P : (D.asSectionRailBoundary hab ρ hρ hadv).RailPath i j) :
    D.BridgeAdjacent hab (ρ i) (ρ j) := by
  refine ⟨fun h => hij (hρ h), P.start, P.finish, P.walk, P.path, P.start_rail,
    P.finish_rail, fun _ hx => D.advancingSectionVertices_within hab ρ (P.in_section hx), ?_⟩
  intro x hx hstart hfinish r hr
  obtain ⟨i, hi⟩ := D.rail_mem_of_advancingSection hab ρ (P.in_section hx) (mem_iUnion.mpr ⟨r, hr⟩)
  exact P.off_rails hx hstart hfinish (mem_iUnion.mpr ⟨i, hi⟩)

/-- A selected component in path or cycle order has no jump in its
actual section carrier. -/
theorem no_jump_of_order (next : Fin k → Fin k → Prop)
    (hordered : ∀ i j, D.BridgeAdjacent hab (ρ i) (ρ j) → next i j ∨ next j i) :
    ¬ (D.asSectionRailBoundary hab ρ hρ hadv).HasJump next := by
  rintro ⟨i, j, hij, hn, hnr, ⟨P⟩⟩
  exact (hordered i j (D.railPath_bridgeAdjacent hab ρ hρ hadv hij P)).elim hn hnr



end RailDecomp


namespace SectionRailBoundary

variable (R : SectionRailBoundary G k)

theorem induced_rail_iff (i : Fin k) (x : R.vertices) :
    x ∈ R.inducedLinkage.rail i ↔ x.val ∈ R.rail i := by
  change x ∈ ((R.walk i).induce R.vertices (fun _ hx => R.within i hx)).support ↔ _
  rw [Walk.support_induce, List.mem_attachWith]
  rfl

theorem induced_vertices_iff (x : R.vertices) :
    x ∈ R.inducedLinkage.vertices ↔ x.val ∈ R.rails := by
  simp only [RailLinkage.vertices, rails, mem_iUnion, R.induced_rail_iff]

theorem induced_edge_iff (i : Fin k) (x y : R.vertices) :
    s(x, y) ∈ (R.inducedLinkage.path i).edgeSet ↔
      s(x.val, y.val) ∈ (R.walk i).edgeSet := by
  have he : Sym2.map Subtype.val '' (R.inducedLinkage.path i).edgeSet = (R.walk i).edgeSet := by
    change Sym2.map (Embedding.induce (G := G) R.vertices).toHom '' (R.inducedLinkage.path i).edgeSet = _
    rw [← Walk.edgeSet_map]
    exact congrArg (fun p => p.edgeSet) ((R.walk i).map_induce (fun _ hx => R.within i hx))
  rw [← he]
  constructor
  · exact fun h => ⟨s(x, y), h, rfl⟩
  · rintro ⟨e, he, heq⟩
    have h : e = s(x, y) := Sym2.map.injective Subtype.val_injective heq
    exact h ▸ he

end SectionRailBoundary

namespace RailDecomp

variable {q n : ℕ} {D : RailDecomp G q (n + 1)}

/-- Stability descends from the normalised slab to the actual section
graph on one moving component. Bridge interiors are retained in full. -/
theorem Homogeneous.section_stable (hD : D.Homogeneous) {a b : Fin (n + 1)} (hab : a < b)
    (ρ : Fin k → Fin q) (hρ : Function.Injective ρ) (hmoving : ∀ i, ¬ D.Stationary (ρ i))
    (hclose : ∀ i r, D.BridgeAdjacent hab.le (ρ i) r → r ∈ range ρ ∨ D.Stationary r)
    (hstable : (D.movingLinkage hab).StableBridges) :
    (D.asSectionRailBoundary hab.le ρ hρ
      (fun i => neq_of_not_stationary hD hab (hmoving i))).inducedLinkage.StableBridges := by
  classical
  let hadv := fun i => neq_of_not_stationary hD hab (hmoving i)
  let R := D.asSectionRailBoundary hab.le ρ hρ hadv
  let L := D.movingLinkage hab
  let A := D.cuts.slab a b \ D.stationaryVertices
  have subA : R.vertices ⊆ A := by
    intro x hx
    exact ⟨D.advancingSectionVertices_within hab.le ρ hx,
      Set.disjoint_left.mp (D.advancingSectionVertices_avoids_stationary hab.le ρ hmoving) hx⟩
  let label (i : Fin k) : D.Moving := by
    refine ⟨ρ i, ?_⟩
    rcases hD.stationary_or_advancing (ρ i) with h | h
    · exact (hmoving i (fun j => h j 0)).elim
    · exact h
  have rail_eq (i : Fin k) : L.rail (label i) = R.rail i := D.movingLinkage_rail hab (label i)
  have rail_global {x : V} (hx : x ∈ R.rails) : x ∈ L.vertices := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact L.rail_subset (label i) ((rail_eq i).symm ▸ hi)
  have rail_local {x : V} (hx : x ∈ R.vertices) (hl : x ∈ L.vertices) : x ∈ R.rails := by
    obtain ⟨r, hr⟩ := mem_iUnion.mp hl
    have h := D.movingLinkage_rail hab r ▸ hr
    obtain ⟨i, hi⟩ := D.rail_mem_of_advancingSection hab.le ρ hx (mem_iUnion.mpr ⟨r.val, h⟩)
    exact mem_iUnion.mpr ⟨i, hi⟩
  have local_portal {x : V} (hx : x ∈ R.portals) : x ∈ L.vertices :=
    rail_global (R.portals_subset_rails hx)
  have closed {x y : V} (hx : x ∈ R.vertices) (ho : x ∉ L.vertices) (hyA : y ∈ A)
      (he : G.Adj x y) : y ∈ R.vertices := by
    have h := D.advancingSection_closed hab.le ρ hρ hadv hclose hx (fun h => ho (local_portal h)) he
    exact h.resolve_right (fun h => hyA.2 (D.advancingSectionStationary_subset hab.le ρ h))
  intro i B hone hB
  change B.attachments.Nonempty at hone
  change B.attachments ⊆ R.inducedLinkage.rail i at hB
  cases B with
  | edge u v he hu hv unused =>
    have hur := (R.induced_rail_iff i u).mp (hB (Or.inl rfl))
    have hvr := (R.induced_rail_iff i v).mp (hB (Or.inr rfl))
    have unusedGlobal (r : D.Moving) : s(u.val, v.val) ∉ (L.path r).edgeSet := by
      intro heR
      have heP := D.movingLinkage_edgeSet hab r ▸ heR
      have huR := (D.route hab.le r.val).fst_mem_support_of_mem_edges heP
      have hr : ρ i = r.val := by
        by_contra hn
        exact Set.disjoint_left.mp (D.route_disjoint hab.le hab.le hn) hur huR
      have heI : s(u.val, v.val) ∈ (R.walk i).edgeSet := by
        change s(u.val, v.val) ∈ (D.route hab.le (ρ i)).edgeSet
        rw [hr]
        exact heP
      exact unused i ((R.induced_edge_iff i u v).mpr heI)
    let E : L.Bridge := .edge u.val v.val ⟨subA u.property, subA v.property, he⟩
      (rail_global ((R.induced_vertices_iff u).mp hu))
      (rail_global ((R.induced_vertices_iff v).mp hv)) unusedGlobal
    apply hstable (label i) E ⟨u.val, Or.inl rfl⟩
    change ({u.val, v.val} : Set V) ⊆ L.rail (label i)
    rw [rail_eq i]
    rintro x (rfl | hr)
    · exact hur
    · obtain rfl := Set.mem_singleton_iff.mp hr
      exact hvr
  | component C hC =>
    let image : Set V := Subtype.val '' C
    have outside {x : R.vertices} (hx : x ∈ C) : x.val ∉ L.vertices := by
      intro h
      exact hC.subset hx ((R.induced_vertices_iff x).mpr (rail_local x.property h))
    have hcomp : ComponentOn (railSection G A) L.verticesᶜ image := by
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact outside hx
      · let f : (G.induce R.vertices).induce C →g (railSection G A).induce image := {
          toFun := fun x => ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
          map_rel' := fun {x y} h => ⟨subA x.val.property, subA y.val.property, h⟩ }
        apply hC.connected.map f
        rintro ⟨x, y, hy, rfl⟩
        exact ⟨⟨y, hy⟩, rfl⟩
      · rintro u v ⟨x, hx, rfl⟩ hv he
        let y : R.vertices := ⟨v, closed x.property (outside hx) he.2.1 he.2.2⟩
        have hy : y ∉ R.inducedLinkage.vertices :=
          fun h => hv (rail_global ((R.induced_vertices_iff y).mp h))
        exact ⟨y, hC.closed hx hy he.2.2, rfl⟩
    let E : L.Bridge := .component image hcomp
    have hE : E.attachments.Nonempty := by
      obtain ⟨u, ⟨x, hx, he⟩, hu⟩ := hone
      exact ⟨u.val, ⟨x.val, ⟨x, hx, rfl⟩, subA x.property, subA u.property, he⟩,
        rail_global ((R.induced_vertices_iff u).mp hu)⟩
    apply hstable (label i) E hE
    rintro u ⟨⟨v, ⟨x, hx, rfl⟩, he⟩, hu⟩
    let z : R.vertices := ⟨u, closed x.property (outside hx) he.2.1 he.2.2⟩
    have hz : z ∈ R.inducedLinkage.vertices := (R.induced_vertices_iff z).mpr (rail_local z.property hu)
    have hzi : z ∈ R.inducedLinkage.rail i := hB ⟨⟨x, hx, he.2.2⟩, hz⟩
    exact (rail_eq i).symm ▸ (R.induced_rail_iff i z).mp hzi



/-- Apply the published drawing alternatives to the same host-graph
section that satisfies the endpoint-allowing separator condition. In path
or cycle order the jump is excluded by actual bridge adjacency. -/
theorem Homogeneous.draw_advancing_section [Finite V]
    (disc : KNTWbdtw_2_3) (cylinder : KNTWbdtw_2_4)
    (hD : D.Homogeneous) (hn : 11 ≤ n)
    (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (hk : 2 ≤ k)
    {a b d : Fin (n + 1)} (hab : a < b) (hbd : b < d)
    (ρ : Fin k → Fin q) (hρ : Function.Injective ρ) (hmoving : ∀ i, ¬ D.Stationary (ρ i))
    (J : SimpleGraph (Fin k)) (hJ : J.Connected) (j : Fin n)
    (hJadj : ∀ ⦃r s⦄, J.Adj r s →
      D.BridgeAdjacent (show j.castSucc ≤ j.succ from Nat.le_succ _) (ρ r) (ρ s))
    (hclose : ∀ i r, D.BridgeAdjacent hab.le (ρ i) r → r ∈ range ρ ∨ D.Stationary r)
    (htwo : ∀ C : D.SlabBridge hab.le, (∃ i, C.attaches (ρ i)) →
      ∃ i j : Fin k, i ≠ j ∧ ∀ r : Fin k, C.attaches (ρ r) → r = i ∨ r = j)
    (hstable : (D.movingLinkage hab).StableBridges)
    (lo hi : Fin 4 → Fin (n + 1)) (hlen : ∀ i, lo i < hi i)
    (hgap : ∀ {i l : Fin 4}, i < l → hi i < lo l) (hend : hi 3 = a) :
    let R := D.asSectionRailBoundary hab.le ρ hρ (fun i => neq_of_not_stationary hD hab (hmoving i))
    ((∀ i j, D.BridgeAdjacent hab.le (ρ i) (ρ j) → railLinearNext i j ∨ railLinearNext j i) →
      (¬ R.HasTwist railLinearNext) → (¬ R.HasTunnel railLinearNext) → Nonempty R.DiscDrawing) ∧
    (3 ≤ k →
      (∀ i j, D.BridgeAdjacent hab.le (ρ i) (ρ j) → railCyclicNext i j ∨ railCyclicNext j i) →
      (¬ R.HasTwist railCyclicNext) → (¬ R.HasTunnel railCyclicNext) → Nonempty R.CylinderDrawing) := by
  dsimp only
  let hadv := fun i => neq_of_not_stationary hD hab (hmoving i)
  let R := D.asSectionRailBoundary hab.le ρ hρ hadv
  let B := D.asSectionBridgeBoundary hab.le ρ hρ hmoving hadv hclose htwo
  have hcut : R.PortalFourConnected :=
    hD.no_small_section_cut hn hconn hfree hk hab hbd ρ hρ hmoving J hJ j
      (fun _ _ h => hJadj h) hclose htwo lo hi hlen (fun h => hgap h) hend
  have hstab := hD.section_stable hab ρ hρ hmoving hclose hstable
  constructor
  · intro order noTwist noTunnel
    exact R.disc_of_no_obstructions disc (by omega) hstab hcut
      (D.no_jump_of_order hab.le ρ hρ hadv railLinearNext order) noTwist noTunnel
  · intro hk3 order noTwist noTunnel
    exact R.cylinder_of_no_obstructions cylinder hk3 hstab hcut (fun _ => B.no_triple_bridge)
      (D.no_jump_of_order hab.le ρ hρ hadv railCyclicNext order) noTwist noTunnel

end RailDecomp

end Paper2
