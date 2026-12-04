module

public import Paper2.ExtremeCapReindex

/-! An arm from the fourth stationary attachment into the far rail,
through a fresh contact in the chosen end collar. -/

@[expose] public section

namespace Paper2.CapModels

open Set SimpleGraph PathRailShifts

variable {V : Type} {G : SimpleGraph V} {q n t : ℕ}
variable {D : RailDecomp G q (n + 1)} {ρ : Fin t ↪ Fin q}
variable {a b : Fin (n + 1)} {d x : V} {f : Fin t}

/-- Keep the extra stationary endpoint separate from the moving support
of its new arm. -/
structure FarEndArm (D : RailDecomp G q (n + 1)) (ρ : Fin t ↪ Fin q)
    (a b c : Fin (n + 1)) (f : Fin t) (d : V) (hab : a ≤ b) where
  walk : G.Walk d (D.contact c (ρ f))
  body : walkVertices walk ⊆ insert d (walkVertices (D.route hab (ρ f)))

namespace FarEndArm

noncomputable def atRight (hab : a ≤ b) (hx : x ∈ (D.route hab (ρ f)).support) (edge : G.Adj d x) :
    FarEndArm D ρ a b b f d hab := by
  classical
  let p := D.route hab (ρ f)
  let w := Walk.cons edge (p.dropUntil x hx)
  refine ⟨w,?_⟩
  intro y hy
  change y ∈ d :: (p.dropUntil x hx).support at hy
  exact (List.mem_cons.mp hy).elim Or.inl (fun h => Or.inr (p.support_dropUntil_subset_support hx h))

noncomputable def atLeft (hab : a ≤ b) (hx : x ∈ (D.route hab (ρ f)).support) (edge : G.Adj d x) :
    FarEndArm D ρ a b a f d hab := by
  classical
  let p := D.route hab (ρ f)
  let w := Walk.cons edge (p.takeUntil x hx).reverse
  refine ⟨w,?_⟩
  intro y hy
  change y ∈ d :: (p.takeUntil x hx).reverse.support at hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (p.support_takeUntil_subset_support hx (by
      rwa [Walk.support_reverse,List.mem_reverse] at h))

variable {c : Fin (n + 1)} {hab : a ≤ b} (F : FarEndArm D ρ a b c f d hab)

theorem support_in_carrier : walkVertices F.walk ⊆ insert d (D.advancingSectionVertices hab ρ) :=
  F.body.trans (Set.insert_subset_insert (D.rail_in_advancingSection hab ρ f))

theorem clean (moving : ¬ D.Stationary (ρ f)) :
    walkVertices F.walk \ {d} ⊆ D.cuts.slab a b \ D.stationaryVertices := by
  rintro y ⟨hy,hn⟩
  exact Routing.route_inside D hab moving ((F.body hy).resolve_left hn)

theorem meets_portal_only {e : Fin (n + 1)} {y : V}
    (hy : y ∈ walkVertices F.walk) (hne : y ≠ d) (hp : y ∈ D.cuts.decomposition.portal e) :
    y = D.contact e (ρ f) := by
  have hm := (F.body hy).resolve_left hne
  exact D.contact_unique e (ρ f) y (D.route_support hab _ hm) hp

theorem disjoint_moving_rail (stat : d ∈ D.stationaryVertices) {u v : Fin (n + 1)} (huv : u ≤ v)
    {j : Fin t} (hne : j ≠ f) (moving : ¬ D.Stationary (ρ j)) :
    Disjoint (walkVertices F.walk) (walkVertices (D.route huv (ρ j))) := by
  apply Set.disjoint_left.mpr
  intro y h₁ h₂
  rcases F.body h₁ with h | h
  · exact Set.disjoint_left.mp (D.route_avoids_stationary huv moving) h₂ (h.symm ▸ stat)
  · exact Set.disjoint_left.mp (D.route_disjoint hab huv (ρ.injective.ne hne.symm)) h h₂

/-- A previous collar shift cannot meet the moving part of the
stationary arm when its slab finishes earlier. Its stationary endpoint
also avoids the shifting route. -/
theorem disjoint_earlier_shift {p : ℕ} {u v : Fin (n + 1)} {s z : Positions p t}
    (R : Routing D ρ u v s z) (hom : D.Homogeneous) (hgap : v < a)
    (stat : d ∈ D.stationaryVertices) (moving : ¬ D.Stationary (ρ f)) (i : Fin p) :
    Disjoint (walkVertices F.walk) (walkVertices (R.walk i)) := by
  apply Set.disjoint_left.mpr
  intro y h₁ h₂
  by_cases hd : y = d
  · exact (R.within i h₂).2 (hd.symm ▸ stat)
  · exact Set.disjoint_left.mp (RailDecomp.slabs_inter_disjoint_off_stationary hom hgap)
      (R.within i h₂) (F.clean moving ⟨h₁,hd⟩)

theorem disjoint_later_shift {p : ℕ} {u v : Fin (n + 1)} {s z : Positions p t}
    (R : Routing D ρ u v s z) (hom : D.Homogeneous) (hgap : b < u)
    (stat : d ∈ D.stationaryVertices) (moving : ¬ D.Stationary (ρ f)) (i : Fin p) :
    Disjoint (walkVertices F.walk) (walkVertices (R.walk i)) := by
  apply Set.disjoint_left.mpr
  intro y h₁ h₂
  by_cases hd : y = d
  · exact (R.within i h₂).2 (hd.symm ▸ stat)
  · exact Set.disjoint_left.mp (RailDecomp.slabs_inter_disjoint_off_stationary hom hgap)
      (F.clean moving ⟨h₁,hd⟩) (R.within i h₂)

end FarEndArm

/-- A bridge to a stationary rail already supplies a neighbour inside
the carrier. Internal vertices of the bridge lie in the attached
off-rail component. -/
theorem stationary_neighbour_in_carrier {r : Fin q} (hab : a ≤ b) (hr : D.Stationary r)
    (i : Fin t) (bridge : D.BridgeAdjacent hab (ρ i) r) :
    ∃ x ∈ D.advancingSectionVertices hab ρ, G.Adj (D.contact 0 r) x := by
  obtain ⟨hneq,u,v,p,hp,hu,hv,hslab,hoff⟩ := bridge
  have he : v = D.contact 0 r := by
    change v ∈ {x | x ∈ (D.route hab r).support} at hv
    rw [D.stationary_route_support hab hr] at hv
    exact Set.mem_singleton_iff.mp hv
  have hne : u ≠ v := fun h => Set.disjoint_left.mp (D.route_disjoint hab hab hneq) hu (h.symm ▸ hv)
  have hpositive : 0 < p.length := Nat.pos_of_ne_zero (fun h => hne
    ((Walk.getVert_zero p).symm.trans (h ▸ Walk.getVert_length p)))
  let m := p.length - 1
  have hm : m + 1 = p.length := by omega
  have hedge : G.Adj (D.contact 0 r) (p.getVert m) := by
    have h := (p.adj_getVert_succ (i := m) (by omega)).symm
    rw [hm, Walk.getVert_length] at h
    exact (congrArg (fun x => G.Adj x (p.getVert m)) he) ▸ h
  refine ⟨p.getVert m,?_,hedge⟩
  by_cases hm0 : m = 0
  · simpa only [hm0,Walk.getVert_zero] using D.rail_in_advancingSection hab ρ i hu
  have hml : m < p.length := by omega
  have hlen : 1 < p.length := by omega
  have off (j : ℕ) (hj : 0 < j) (hj' : j < p.length) : p.getVert j ∈ D.slabOffRails hab := by
    refine ⟨hslab _ (p.getVert_mem_support j),?_⟩
    intro h
    obtain ⟨s,hs⟩ := mem_iUnion.mp h
    exact hoff _ (p.getVert_mem_support j)
      (fun h => hj.ne' ((hp.getVert_eq_start_iff hj'.le).mp h))
      (fun h => hj'.ne ((hp.getVert_eq_end_iff hj'.le).mp h)) s hs
  let point (j : ℕ) (hj : 0 < j) (hj' : j < p.length) : D.slabOffRails hab :=
    ⟨p.getVert j,off j hj hj'⟩
  let z := point 1 (by decide) hlen
  let C : D.SlabBridge hab := (G.induce (D.slabOffRails hab)).connectedComponentMk z
  have hz : z ∈ C.supp := ConnectedComponent.connectedComponentMk_mem
  have hAttach : C.attaches (ρ i) :=
    ⟨u,hu,z,hz,by simpa [z,point] using (p.adj_getVert_succ (i := 0) hpositive).symm⟩
  have mem (j : ℕ) (hj : 0 < j) (hj' : j < p.length) : point j hj hj' ∈ C.supp := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases he : j = 0
      · subst j
        exact hz
      · exact C.mem_supp_of_adj_mem_supp (ih (by omega) (by omega))
          (p.adj_getVert_succ (by omega))
  exact D.bridge_in_advancingSection hab ρ ⟨i,hAttach⟩ ⟨point m (by omega) hml,mem m (by omega) hml,rfl⟩

/-- The extra stationary vertex can be prolonged from an arbitrarily
small fresh subslab of the strip. Homogeneity supplies the local
attachment, and far-side exclusivity identifies its rail. -/
theorem far_neighbour_in_subslab
    (hom : D.Homogeneous) {a b u v : Fin (n + 1)} (hab : a < b) (huv : u < v)
    (hau : a ≤ u) (hvb : v ≤ b) (attached : d ∈ D.advancingSectionStationary hab.le ρ)
    (onlyFar : ∀ x ∈ D.advancingSectionVertices hab.le ρ, G.Adj d x →
      x ∈ (D.route hab.le (ρ f)).support) :
    ∃ x ∈ (D.route huv.le (ρ f)).support, G.Adj d x := by
  obtain ⟨r,hr,rfl,i,hi⟩ := attached
  obtain ⟨j,_,_,e⟩ := (D.bridgeAdjacent_iff_exists_fine hab).mp hi
  have E := hom.bridgeAdjacent_in_slab huv j e
  obtain ⟨x,hx,edge⟩ := stationary_neighbour_in_carrier huv.le hr i E
  have hfar := onlyFar x (component_mono ρ hab.le huv.le hau hvb hx) edge
  have hslab := D.advancingSectionVertices_within huv.le ρ hx
  have hx' : x ∈ ({z | z ∈ (D.route hab.le (ρ f)).support} ∩ D.cuts.slab u v) := ⟨hfar,hslab⟩
  rw [D.route_support_restrict hab.le huv.le hau hvb] at hx'
  exact ⟨x,hx',edge⟩

end Paper2.CapModels
