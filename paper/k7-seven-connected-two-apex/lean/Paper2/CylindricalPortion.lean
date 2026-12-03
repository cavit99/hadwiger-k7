module

public import Paper2.RootedRings

/-! Cylindrical portions and the registration of their annular layers. -/

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S : Set V} {m t : ℕ}

/-- A cylindrical portion in the graph after deleting `S`, with genuine
rooted cycle minors and a complementary subgraph. -/
structure CylindricalPortion (G : SimpleGraph V) (S : Set V) (m t : ℕ) where
  length_pos : 0 < m
  circumference : 3 ≤ t
  portal : Fin (m + 1) → (Fin t ↪ V)
  disjoint_portals : Pairwise fun i j => Disjoint (range (portal i)) (range (portal j))
  layer : Fin m → G.Subgraph
  connected : ∀ i, (layer i).Connected
  left_portal : ∀ i, range (portal i.castSucc) ⊆ (layer i).verts
  right_portal : ∀ i, range (portal i.succ) ⊆ (layer i).verts
  consecutive : ∀ i j, i.succ = j.castSucc →
    (layer i).verts ∩ (layer j).verts = range (portal i.succ)
  separated : ∀ i j, i.succ < j.castSucc → Disjoint (layer i).verts (layer j).verts
  exterior : G.Subgraph
  union_deleted : (⨆ i, layer i) ⊔ exterior = (⊤ : G.Subgraph).induce Sᶜ
  exterior_portals : (⨆ i, layer i).verts ∩ exterior.verts =
    range (portal 0) ∪ range (portal (Fin.last m))
  cycle : ∀ i, MinorModel (railCycle t) (layer i).coe
  cycle_left : ∀ i j, ⟨portal i.castSucc j, left_portal i ⟨j, rfl⟩⟩ ∈ (cycle i).bag j
  cycle_right : ∀ i j, ⟨portal i.succ j, right_portal i ⟨j, rfl⟩⟩ ∈ (cycle i).bag j

namespace CylindricalPortion

variable (P : CylindricalPortion G S m t)

def core : G.Subgraph := ⨆ i, P.layer i

theorem vertex_in_layer {x : V} : x ∈ P.core.verts ↔ ∃ i, x ∈ (P.layer i).verts := by
  change x ∈ (⨆ i, P.layer i).verts ↔ _
  simp

theorem edge_in_layer {x y : V} : P.core.Adj x y ↔ ∃ i, (P.layer i).Adj x y :=
  Subgraph.iSup_adj

theorem vertex_of_layer (i : Fin m) : (P.layer i).verts ⊆ P.core.verts :=
  fun _ hx => P.vertex_in_layer.mpr ⟨i, hx⟩

theorem edge_of_layer (i : Fin m) {x y : V} (h : (P.layer i).Adj x y) :
    P.core.Adj x y := P.edge_in_layer.mpr ⟨i, h⟩

/-- The drawn vertices and edges of one layer, in a drawing of the
whole cylindrical portion. -/
def layerImage (E : HP25.PlaneEmbedding P.core.spanningCoe P.core.verts) (i : Fin m) : Set ℂ :=
  E.pt '' (P.layer i).verts ∪ {z | ∃ u v, (P.layer i).Adj u v ∧ z ∈ E.line u v}

end CylindricalPortion

/-- A drawing of the whole portion in consecutive round annuli.
No other point of a vertex or edge meets a joining circle. -/
structure DrawnCylindricalPortion (P : CylindricalPortion G S m t) where
  radius : Fin (m + 1) → ℝ
  radius_pos : ∀ i, 0 < radius i
  radius_order : StrictMono radius
  embedding : HP25.PlaneEmbedding P.core.spanningCoe P.core.verts
  layers : ∀ i : Fin m, P.layerImage embedding i ⊆
    {z : ℂ | radius i.castSucc ≤ ‖z‖ ∧ ‖z‖ ≤ radius i.succ}
  cuffs : ∀ i, embedding.U ∩ {z : ℂ | ‖z‖ = radius i} =
    range (embedding.pt ∘ P.portal i)
  portal_order : ∀ i, ClockwiseCircleOrder (radius i) (embedding.pt ∘ P.portal i)

/-- The precise drawn-cylinder implication of Paper 2, Theorem 5.3(1).
This statement is reserved as an explicit paper obligation until its
proof is formalised. -/
def DrawnCylinderConclusion : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V) (m t : ℕ),
    IsSevenConnected G → ¬ HasK7Minor G →
    (1000 * (t + 1) ^ 3) ^ (S.ncard + 1) * S.ncard.factorial ≤ m →
    ∀ P : CylindricalPortion G S m t, Nonempty (DrawnCylindricalPortion P) → IsTwoApex G

/-- Local drawings placed in adjacent annuli and already reparameterised
so their common portal points agree. A seam edge has one owner because
the open drawn edge cannot lie on a joining circle. -/
structure RegisteredAnnularLayers (P : CylindricalPortion G S m t) where
  radius : Fin (m + 1) → ℝ
  radius_pos : ∀ i, 0 < radius i
  radius_order : StrictMono radius
  point : Fin (m + 1) → Fin t → ℂ
  order : ∀ i, ClockwiseCircleOrder (radius i) (point i)
  drawing : ∀ i, HP25.PlaneEmbedding (P.layer i).spanningCoe (P.layer i).verts
  within : ∀ i : Fin m, (drawing i).U ⊆ {z : ℂ | radius i.castSucc ≤ ‖z‖ ∧ ‖z‖ ≤ radius i.succ}
  left_matches : ∀ i j, (drawing i).pt (P.portal i.castSucc j) = point i.castSucc j
  right_matches : ∀ i j, (drawing i).pt (P.portal i.succ j) = point i.succ j
  left_only : ∀ i z, z ∈ (drawing i).U → ‖z‖ = radius i.castSucc → z ∈ range (point i.castSucc)
  right_only : ∀ i z, z ∈ (drawing i).U → ‖z‖ = radius i.succ → z ∈ range (point i.succ)
  edge_owner : ∀ i j u v, (P.layer i).Adj u v → (P.layer j).Adj u v → i = j


namespace RegisteredAnnularLayers

variable {P : CylindricalPortion G S m t} (F : RegisteredAnnularLayers P)

theorem shared_vertex_point {i j : Fin m} {x : V}
    (hi : x ∈ (P.layer i).verts) (hj : x ∈ (P.layer j).verts) :
    (F.drawing i).pt x = (F.drawing j).pt x := by
  have order {i j : Fin m} (hlt : i < j) (hi : x ∈ (P.layer i).verts)
      (hj : x ∈ (P.layer j).verts) : (F.drawing i).pt x = (F.drawing j).pt x := by
    have hle : i.succ ≤ j.castSucc := hlt
    rcases lt_or_eq_of_le hle with h | he
    · exact (Set.disjoint_left.mp (P.separated i j h) hi hj).elim
    · have hx : x ∈ range (P.portal i.succ) := P.consecutive i j he ▸ ⟨hi, hj⟩
      obtain ⟨r, rfl⟩ := hx
      rw [F.right_matches, he, F.left_matches]
  rcases lt_trichotomy i j with h | rfl | h
  · exact order h hi hj
  · rfl
  · exact (order h hj hi).symm

private theorem either_portal_point {i j : Fin m} (h : i.succ = j.castSucc) (r : Fin t) :
    (F.drawing i).pt (P.portal i.succ r) = F.point i.succ r ∧
      (F.drawing j).pt (P.portal i.succ r) = F.point i.succ r := by
  refine ⟨F.right_matches i r, ?_⟩
  rw [h, F.left_matches]

/-- A point used by two different local drawings is precisely the
point of a common portal vertex. -/
theorem common_vertex_of_shared_point {i j : Fin m} (hne : i ≠ j) {z : ℂ}
    (hi : z ∈ (F.drawing i).U) (hj : z ∈ (F.drawing j).U) :
    ∃ u ∈ (P.layer i).verts, u ∈ (P.layer j).verts ∧
      (F.drawing i).pt u = z ∧ (F.drawing j).pt u = z := by
  have order {i j : Fin m} (hlt : i < j) (hi : z ∈ (F.drawing i).U)
      (hj : z ∈ (F.drawing j).U) :
      ∃ u ∈ (P.layer i).verts, u ∈ (P.layer j).verts ∧
        (F.drawing i).pt u = z ∧ (F.drawing j).pt u = z := by
    have hle : i.succ ≤ j.castSucc := hlt
    have hn : F.radius j.castSucc ≤ F.radius i.succ := (F.within j hj).1.trans (F.within i hi).2
    have he : i.succ = j.castSucc := by
      rcases lt_or_eq_of_le hle with h | he
      · exact (not_lt_of_ge hn (F.radius_order h)).elim
      · exact he
    have hnorm : ‖z‖ = F.radius i.succ :=
      le_antisymm (F.within i hi).2 (he.symm ▸ (F.within j hj).1)
    obtain ⟨r, hr⟩ := F.right_only i z hi hnorm
    have hL := P.right_portal i ⟨r, rfl⟩
    have hR : P.portal i.succ r ∈ (P.layer j).verts := he.symm ▸ P.left_portal j ⟨r, rfl⟩
    have values := F.either_portal_point he r
    exact ⟨P.portal i.succ r, hL, hR, values.1.trans hr, values.2.trans hr⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact order h hi hj
  · obtain ⟨u, hu, hv, hq, hp⟩ := order h hj hi
    exact ⟨u, hv, hu, hp, hq⟩

noncomputable def gluedPoint (x : V) : ℂ := by
  classical
  exact if h : ∃ i, x ∈ (P.layer i).verts then (F.drawing h.choose).pt x else 0

theorem gluedPoint_eq {i : Fin m} {x : V} (hx : x ∈ (P.layer i).verts) :
    F.gluedPoint x = (F.drawing i).pt x := by
  classical
  let h : ∃ j, x ∈ (P.layer j).verts := ⟨i, hx⟩
  unfold gluedPoint
  rw [dite_eq_left h]
  exact F.shared_vertex_point h.choose_spec hx

noncomputable def gluedLine (u v : V) : Set ℂ := by
  classical
  exact if h : ∃ i, (P.layer i).Adj u v then (F.drawing h.choose).line u v else ∅

theorem gluedLine_eq {i : Fin m} {u v : V} (h : (P.layer i).Adj u v) :
    F.gluedLine u v = (F.drawing i).line u v := by
  classical
  let h' : ∃ j, (P.layer j).Adj u v := ⟨i, h⟩
  unfold gluedLine
  rw [dite_eq_left h', F.edge_owner h'.choose i u v h'.choose_spec h]

private theorem point_in_local {i : Fin m} {x : V} (hx : x ∈ (P.layer i).verts) :
    (F.drawing i).pt x ∈ (F.drawing i).U := Or.inl ⟨x, hx, rfl⟩

private theorem line_in_local {i : Fin m} {u v : V} (h : (P.layer i).Adj u v) :
    (F.drawing i).line u v ⊆ (F.drawing i).U := by
  intro z hz
  exact Or.inr (mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨(P.layer i).edge_vert h,
    mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨(P.layer i).edge_vert ((P.layer i).adj_symm h),
      mem_iUnion.mpr ⟨h, hz⟩⟩⟩⟩⟩)

/-- The glued global plane embedding. Edges in different annuli can
meet only at the point of a common portal endpoint. -/
noncomputable def gluedEmbedding [Finite V] :
    HP25.PlaneEmbedding P.core.spanningCoe P.core.verts where
  pt := F.gluedPoint
  line := F.gluedLine
  finite := Set.toFinite _
  injOn := by
    intro u hu v hv e
    obtain ⟨i, hi⟩ := P.vertex_in_layer.mp hu
    obtain ⟨j, hj⟩ := P.vertex_in_layer.mp hv
    rw [F.gluedPoint_eq hi, F.gluedPoint_eq hj] at e
    by_cases he : i = j
    · subst j
      exact (F.drawing i).injOn hi hj e
    · have hvDraw : (F.drawing i).pt u ∈ (F.drawing j).U := e.symm ▸ point_in_local F hj
      obtain ⟨x, hx, hx', ei, ej⟩ :=
        F.common_vertex_of_shared_point he (point_in_local F hi) hvDraw
      exact ((F.drawing i).injOn hx hi ei).symm.trans ((F.drawing j).injOn hx' hj (ej.trans e))
  line_comm := by
    intro u v
    classical
    by_cases h : ∃ i, (P.layer i).Adj u v
    · obtain ⟨i, hi⟩ := h
      rw [F.gluedLine_eq hi, F.gluedLine_eq ((P.layer i).adj_symm hi)]
      exact (F.drawing i).line_comm u v
    · have hr : ¬ ∃ i, (P.layer i).Adj v u := fun ⟨i, hi⟩ => h ⟨i, (P.layer i).adj_symm hi⟩
      simp [gluedLine, h, hr]
  isLine := by
    intro u _ v _ h
    obtain ⟨i, hi⟩ := P.edge_in_layer.mp h
    have hu := (P.layer i).edge_vert hi
    have hv := (P.layer i).edge_vert ((P.layer i).adj_symm hi)
    rw [F.gluedLine_eq hi, F.gluedPoint_eq hu, F.gluedPoint_eq hv]
    exact (F.drawing i).isLine u hu v hv hi
  inter := by
    intro u _ v _ x _ y _ huv hxy hn z hz
    obtain ⟨i, hi⟩ := P.edge_in_layer.mp huv
    obtain ⟨j, hj⟩ := P.edge_in_layer.mp hxy
    have hu := (P.layer i).edge_vert hi
    have hv := (P.layer i).edge_vert ((P.layer i).adj_symm hi)
    have hx := (P.layer j).edge_vert hj
    have hy := (P.layer j).edge_vert ((P.layer j).adj_symm hj)
    change z ∈ F.gluedLine u v ∩ F.gluedLine x y at hz
    rw [F.gluedLine_eq hi, F.gluedLine_eq hj] at hz
    by_cases hij : i = j
    · subst j
      obtain ⟨w, hw, he⟩ := (F.drawing i).inter u hu v hv x hx y hy hi hj hn hz
      have hwi : w ∈ (P.layer i).verts := by
        rcases hw.1 with rfl | hw
        · exact hu
        · obtain rfl := Set.mem_singleton_iff.mp hw
          exact hv
      exact ⟨w, hw, (F.gluedPoint_eq hwi).trans he⟩
    · obtain ⟨w, hwi, hwj, hzi, hzj⟩ := F.common_vertex_of_shared_point hij
        (line_in_local F hi hz.1) (line_in_local F hj hz.2)
      have hwi' := (F.drawing i).avoid u hu v hv hi w hwi (hzi.symm ▸ hz.1)
      have hwj' := (F.drawing j).avoid x hx y hy hj w hwj (hzj.symm ▸ hz.2)
      exact ⟨w, ⟨hwi', hwj'⟩, (F.gluedPoint_eq hwi).trans hzi⟩
  avoid := by
    intro u _ v _ he x hx hz
    obtain ⟨i, hi⟩ := P.edge_in_layer.mp he
    obtain ⟨j, hj⟩ := P.vertex_in_layer.mp hx
    have hu := (P.layer i).edge_vert hi
    have hv := (P.layer i).edge_vert ((P.layer i).adj_symm hi)
    change F.gluedPoint x ∈ F.gluedLine u v at hz
    rw [F.gluedPoint_eq hj, F.gluedLine_eq hi] at hz
    by_cases hij : i = j
    · subst j
      exact (F.drawing i).avoid u hu v hv hi x hj hz
    · obtain ⟨w, hwi, hwj, hzi, hzj⟩ := F.common_vertex_of_shared_point hij
        (line_in_local F hi hz) (point_in_local F hj)
      have h := (F.drawing i).avoid u hu v hv hi w hwi (hzi.symm ▸ hz)
      exact ((F.drawing j).injOn hwj hj hzj) ▸ h



variable [Finite V]

theorem layerImage_glued (i : Fin m) :
    P.layerImage F.gluedEmbedding i = (F.drawing i).U := by
  apply Set.Subset.antisymm
  · rintro z (⟨x, hx, rfl⟩ | ⟨u, v, he, hz⟩)
    · change F.gluedPoint x ∈ (F.drawing i).U
      rw [F.gluedPoint_eq hx]
      exact point_in_local F hx
    · change z ∈ F.gluedLine u v at hz
      rw [F.gluedLine_eq he] at hz
      exact line_in_local F he hz
  · rintro z (⟨x, hx, rfl⟩ | h)
    · exact Or.inl ⟨x, hx, F.gluedPoint_eq hx⟩
    · obtain ⟨u, h⟩ := mem_iUnion.mp h
      obtain ⟨hu, h⟩ := mem_iUnion.mp h
      obtain ⟨v, h⟩ := mem_iUnion.mp h
      obtain ⟨hv, h⟩ := mem_iUnion.mp h
      obtain ⟨he, hz⟩ := mem_iUnion.mp h
      refine Or.inr ⟨u, v, he, ?_⟩
      change z ∈ F.gluedLine u v
      rw [F.gluedLine_eq he]
      exact hz

private theorem glued_U :
    F.gluedEmbedding.U = ⋃ i, (F.drawing i).U := by
  apply Set.Subset.antisymm
  · rintro z (⟨x, hx, rfl⟩ | h)
    · obtain ⟨i, hi⟩ := P.vertex_in_layer.mp hx
      refine mem_iUnion.mpr ⟨i, ?_⟩
      change F.gluedPoint x ∈ (F.drawing i).U
      rw [F.gluedPoint_eq hi]
      exact point_in_local F hi
    · obtain ⟨u, h⟩ := mem_iUnion.mp h
      obtain ⟨_, h⟩ := mem_iUnion.mp h
      obtain ⟨v, h⟩ := mem_iUnion.mp h
      obtain ⟨_, h⟩ := mem_iUnion.mp h
      obtain ⟨he, hz⟩ := mem_iUnion.mp h
      obtain ⟨i, hi⟩ := P.edge_in_layer.mp he
      change z ∈ F.gluedLine u v at hz
      rw [F.gluedLine_eq hi] at hz
      exact mem_iUnion.mpr ⟨i, line_in_local F hi hz⟩
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    rw [← F.layerImage_glued i] at hi
    rcases hi with ⟨x, hx, rfl⟩ | ⟨u, v, he, hz⟩
    · exact Or.inl ⟨x, P.vertex_of_layer i hx, rfl⟩
    · exact Or.inr (mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨P.vertex_of_layer i he.fst_mem,
        mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨P.vertex_of_layer i he.snd_mem,
          mem_iUnion.mpr ⟨P.edge_of_layer i he, hz⟩⟩⟩⟩⟩)

theorem glued_portal (i : Fin (m + 1)) (r : Fin t) :
    P.portal i r ∈ P.core.verts ∧ F.gluedEmbedding.pt (P.portal i r) = F.point i r := by
  apply Fin.lastCases (motive := fun i =>
    P.portal i r ∈ P.core.verts ∧ F.gluedEmbedding.pt (P.portal i r) = F.point i r) _ _ i
  · let j : Fin m := ⟨m - 1, by have := P.length_pos; omega⟩
    have he : j.succ = Fin.last m := Fin.ext (by have := P.length_pos; change m - 1 + 1 = m; omega)
    have hj := P.right_portal j ⟨r, rfl⟩
    rw [← he]
    exact ⟨P.vertex_of_layer j hj, (F.gluedPoint_eq hj).trans (F.right_matches j r)⟩
  · intro j
    have hj := P.left_portal j ⟨r, rfl⟩
    exact ⟨P.vertex_of_layer j hj, (F.gluedPoint_eq hj).trans (F.left_matches j r)⟩

omit [Finite V] in
private theorem portal_norm (i : Fin (m + 1)) (r : Fin t) : ‖F.point i r‖ = F.radius i := by
  obtain ⟨θ, _, _, hθ⟩ := F.order i
  rw [hθ r, norm_mul, Complex.norm_real, Real.norm_of_nonneg (F.radius_pos i).le,
    Complex.norm_exp]
  simp [Complex.mul_re]

/-- Registered annuli glue to the precise drawn portion, with no
extra incidences on any joining circle. -/
noncomputable def glue : DrawnCylindricalPortion P where
  radius := F.radius
  radius_pos := F.radius_pos
  radius_order := F.radius_order
  embedding := F.gluedEmbedding
  layers := fun i => by rw [F.layerImage_glued]; exact F.within i
  cuffs := by
    intro j
    apply Set.Subset.antisymm
    · rintro z ⟨hz, hr⟩
      rw [F.glued_U] at hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      change ‖z‖ = F.radius j at hr
      have bounded := F.within i hi
      change F.radius i.castSucc ≤ ‖z‖ ∧ ‖z‖ ≤ F.radius i.succ at bounded
      rw [hr] at bounded
      have hleft : i.castSucc ≤ j := F.radius_order.le_iff_le.mp bounded.1
      have hright : j ≤ i.succ := F.radius_order.le_iff_le.mp bounded.2
      have hend : i.castSucc = j ∨ j = i.succ := by
        have hL : i.val ≤ j.val := hleft
        have hR : j.val ≤ i.val + 1 := hright
        by_cases he : i.val = j.val
        · exact Or.inl (Fin.ext he)
        · exact Or.inr (Fin.ext (by change j.val = i.val + 1; omega))
      rcases hend with rfl | rfl
      · obtain ⟨r, he⟩ := F.left_only i z hi hr
        exact ⟨r, (F.glued_portal i.castSucc r).2.trans he⟩
      · obtain ⟨r, he⟩ := F.right_only i z hi hr
        exact ⟨r, (F.glued_portal i.succ r).2.trans he⟩
    · rintro z ⟨i, rfl⟩
      obtain ⟨hmem, he⟩ := F.glued_portal j i
      refine ⟨Or.inl ⟨P.portal j i, hmem, rfl⟩, ?_⟩
      change ‖F.gluedEmbedding.pt (P.portal j i)‖ = F.radius j
      rw [he]
      exact F.portal_norm j i
  portal_order := by
    intro i
    have he : F.gluedEmbedding.pt ∘ P.portal i = F.point i :=
      funext (fun r => (F.glued_portal i r).2)
    rw [he]
    exact F.order i

end RegisteredAnnularLayers


/-- The cyclic case closes from the explicit Theorem 5.3(1) obligation
as soon as the host portion and its registered annular layers exist. -/
theorem two_apex_of_registered_cylinder [Finite V] (close : DrawnCylinderConclusion)
    (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (hlength : (1000 * (t + 1) ^ 3) ^ (S.ncard + 1) * S.ncard.factorial ≤ m)
    (P : CylindricalPortion G S m t) (F : RegisteredAnnularLayers P) : IsTwoApex G :=
  close G S m t hconn hfree hlength P ⟨F.glue⟩

end Paper2
